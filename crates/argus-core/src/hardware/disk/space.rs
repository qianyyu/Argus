//! Used and free space of local volumes, read off the sampling thread.
//!
//! `GetDiskFreeSpaceExW` opens the volume's root: it can block for as long as
//! a failing storage stack does, and a read the file system cannot answer from
//! memory starts a hard disk that has powered down. Each letter is therefore
//! read on its own short-lived thread, and only once the workers of the disks
//! under it have just found them awake (`Pulse`). A disk that is not known to
//! be solid state is besides read only after transfers that others caused:
//! without any its space has not changed, and it can spin down.

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, mpsc::Sender};
use std::time::{Duration, Instant};

use windows::Win32::Storage::FileSystem::{GetDiskFreeSpaceExW, GetDriveTypeW};
use windows::Win32::System::Diagnostics::Debug::{SEM_FAILCRITICALERRORS, SetThreadErrorMode};
use windows::core::PCWSTR;

use super::volume_probe::{MappedLetter, letter_name};
use super::worker::STALE_AFTER;
use super::{
    Backoff, DRIVE_FIXED, DRIVE_REMOVABLE, SLOW_STALL_THRESHOLD, VolumeSpace, native_code,
};
use crate::util::wide;

/// Free space changes slowly.
const REFRESH_EVERY: Duration = Duration::from_secs(30);
/// Before a volume that could not be read (no file system yet) is tried again.
const RETRY_AFTER: Duration = Duration::from_secs(15);
/// Before disks found asleep or idle are looked at again.
const RECHECK_AFTER: Duration = Duration::from_secs(5);
/// What a worker found out about its disk goes for this long.
const PULSE_FRESH: Duration = Duration::from_secs(5);
/// Threads that may hang on one letter, as in `volume_probe`.
const MAX_IN_FLIGHT_PER_LETTER: u8 = 2;
/// `FVE_E_LOCKED_VOLUME`: BitLocker has not unlocked the volume.
const ERROR_VOLUME_LOCKED: u32 = 0x8031_0000;

/// Read and write counts of a disk.
pub(super) type Transfers = (u32, u32);

/// A disk as its worker has just found it.
#[derive(Debug, Clone, Copy)]
pub(super) struct Pulse {
    pub(super) at: Instant,
    /// None without physical counters.
    pub(super) transfers: Option<Transfers>,
    /// None when the worker was not asked for the power state.
    pub(super) awake: Option<bool>,
    /// Not known to be solid state.
    pub(super) spinning: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SpaceOutcome {
    Known { total: u64, free: u64 },
    Locked,
    Failed(u32),
}

#[derive(Debug)]
pub(super) struct SpaceReply {
    slot: usize,
    generation: u64,
    outcome: SpaceOutcome,
    elapsed: Duration,
    finished_at: Instant,
}

pub(super) type SpaceProber = Arc<dyn Fn(&str) -> SpaceOutcome + Send + Sync>;

#[derive(Default)]
struct Letter {
    /// The mapping this space belongs to (`MappedLetter::generation`).
    generation: Option<u64>,
    disks: Vec<u32>,
    outcome: Option<SpaceOutcome>,
    /// When it is read next; at once without one.
    next: Option<Instant>,
    /// When the running read for the current mapping began.
    started: Option<Instant>,
    in_flight: u8,
    backoff: Backoff,
    /// Transfers of each of `disks` right after the last read, which may have
    /// caused some itself; none before one.
    seen: Vec<Option<Transfers>>,
    /// `seen` is to be taken from the next pulses.
    settle: bool,
}

impl Letter {
    fn due(&self, now: Instant) -> bool {
        self.generation.is_some()
            && self.started.is_none()
            && !self.settle
            && self.in_flight < MAX_IN_FLIGHT_PER_LETTER
            && !self.backoff.active(now)
            && self.next.is_none_or(|at| now >= at)
    }

    /// Whether reading it now neither wakes a disk nor keeps one awake.
    fn quiet(&self, pulses: &[Pulse]) -> bool {
        pulses.iter().all(|pulse| pulse.awake == Some(true))
            && pulses.iter().enumerate().any(|(at, pulse)| {
                !pulse.spinning
                    || pulse.transfers.is_none()
                    || self
                        .seen
                        .get(at)
                        .is_none_or(|seen| *seen != pulse.transfers)
            })
    }
}

pub(super) struct SpaceReader {
    letters: [Letter; 26],
    probe: SpaceProber,
}

impl SpaceReader {
    pub(super) fn new() -> Self {
        Self::with_probe(Arc::new(read_native))
    }

    pub(super) fn with_probe(probe: SpaceProber) -> Self {
        Self {
            letters: std::array::from_fn(|_| Letter::default()),
            probe,
        }
    }

    /// Follows the letters `mapped` to local disks. A letter that comes, goes
    /// or changes, or a device change (`changed`), has all of them read again.
    pub(super) fn sync(&mut self, mapped: [Option<MappedLetter<'_>>; 26], changed: bool) {
        let mut changed = changed;
        for (letter, mapped) in self.letters.iter_mut().zip(mapped) {
            let generation = mapped.as_ref().map(|mapped| mapped.generation);
            let disks = mapped.map_or(&[][..], |mapped| mapped.disks);
            if letter.generation != generation || letter.disks != disks {
                *letter = Letter {
                    generation,
                    disks: disks.to_vec(),
                    in_flight: letter.in_flight,
                    ..Letter::default()
                };
                changed = true;
            }
        }
        if changed {
            for letter in &mut self.letters {
                letter.next = None;
            }
        }
    }

    /// The disks whose power state decides whether a letter is read now.
    pub(super) fn wanted(&self, now: Instant) -> HashSet<u32> {
        self.letters
            .iter()
            .filter(|letter| letter.due(now))
            .flat_map(|letter| letter.disks.iter().copied())
            .collect()
    }

    /// Starts reading the letters that are due and whose disks allow it, by
    /// what their workers found (`pulses`, by disk). A letter on a disk without
    /// a worker's answer is not read: nothing tells whether that disk sleeps.
    pub(super) fn dispatch<E: Send + 'static>(
        &mut self,
        now: Instant,
        pulses: &HashMap<u32, Pulse>,
        sink: &Sender<E>,
        wrap: fn(SpaceReply) -> E,
    ) -> usize {
        let mut dispatched = 0;
        for (slot, letter) in self.letters.iter_mut().enumerate() {
            let Some(generation) = letter.generation else {
                continue;
            };
            let found: Option<Vec<Pulse>> = letter
                .disks
                .iter()
                .map(|disk| pulses.get(disk).copied())
                .collect();
            let Some(found) = found.filter(|found| {
                !found.is_empty()
                    && found
                        .iter()
                        .all(|pulse| now.saturating_duration_since(pulse.at) <= PULSE_FRESH)
            }) else {
                continue;
            };
            if letter.settle {
                letter.seen = found.iter().map(|pulse| pulse.transfers).collect();
                letter.settle = false;
                continue;
            }
            if !letter.due(now) || found.iter().any(|pulse| pulse.awake.is_none()) {
                continue;
            }
            if !letter.quiet(&found) {
                letter.next = Some(now + RECHECK_AFTER);
                continue;
            }
            let probe = self.probe.clone();
            let tx = sink.clone();
            let name = letter_name(slot);
            let started = std::thread::Builder::new()
                .name(format!("argus-space-{}", &name[..1]))
                .spawn(move || {
                    let started = Instant::now();
                    let outcome = probe(&name);
                    let finished_at = Instant::now();
                    let _ = tx.send(wrap(SpaceReply {
                        slot,
                        generation,
                        outcome,
                        elapsed: finished_at.saturating_duration_since(started),
                        finished_at,
                    }));
                });
            if started.is_ok() {
                letter.started = Some(now);
                letter.in_flight += 1;
                dispatched += 1;
            }
        }
        dispatched
    }

    pub(super) fn apply(&mut self, reply: SpaceReply) {
        let Some(letter) = self.letters.get_mut(reply.slot) else {
            return;
        };
        letter.in_flight = letter.in_flight.saturating_sub(1);
        if letter.generation != Some(reply.generation) || letter.started.is_none() {
            return;
        }
        letter.started = None;
        letter.settle = true;
        letter.outcome = Some(reply.outcome);
        let error = match reply.outcome {
            SpaceOutcome::Failed(code) => Some(code),
            SpaceOutcome::Known { .. } | SpaceOutcome::Locked => None,
        };
        letter
            .backoff
            .observe(reply.finished_at, reply.elapsed, error);
        letter.next = Some(
            reply.finished_at
                + if error.is_some() {
                    RETRY_AFTER
                } else {
                    REFRESH_EVERY
                },
        );
        // Empty readers and unformatted volumes are ordinary.
        let expected = matches!(error, None | Some(21 | 1005 | 1112));
        if !expected || reply.elapsed >= SLOW_STALL_THRESHOLD {
            let facts = error.map_or_else(|| "slow".into(), crate::diagnostics::code);
            crate::diagnostics::warn_with_detail(
                "disk.space",
                format!("volume={}; {facts}", letter_name(reply.slot)),
                format!("; elapsed_ms={}", reply.elapsed.as_millis()),
            );
        }
    }

    /// The space of `volumes` as last read. A sleeping disk keeps it; a volume
    /// that does not answer, or was never read, has none.
    pub(super) fn of(&self, volumes: &[String], now: Instant) -> Vec<VolumeSpace> {
        volumes
            .iter()
            .map(|volume| {
                let letter = volume
                    .bytes()
                    .next()
                    .and_then(|byte| byte.checked_sub(b'A'))
                    .and_then(|slot| self.letters.get(usize::from(slot)));
                let outcome = letter
                    .filter(|letter| {
                        letter
                            .started
                            .is_none_or(|at| now.saturating_duration_since(at) <= STALE_AFTER)
                    })
                    .and_then(|letter| letter.outcome);
                let (total, free) = match outcome {
                    Some(SpaceOutcome::Known { total, free }) => (Some(total), Some(free)),
                    _ => (None, None),
                };
                VolumeSpace {
                    volume: volume.clone(),
                    total,
                    free,
                    locked: outcome == Some(SpaceOutcome::Locked),
                }
            })
            .collect()
    }
}

fn read_native(letter: &str) -> SpaceOutcome {
    let root = wide(&format!(r"{letter}\"));
    let root = PCWSTR(root.as_ptr());
    // The letter may name a network share by now.
    let kind = unsafe { GetDriveTypeW(root) };
    if kind != DRIVE_FIXED && kind != DRIVE_REMOVABLE {
        return SpaceOutcome::Failed(15);
    }
    // An emptied card reader must not have Windows ask for a disk.
    let _ = unsafe { SetThreadErrorMode(SEM_FAILCRITICALERRORS, None) };
    let (mut available, mut total) = (0, 0);
    // With a quota, both figures are the account's own, as in Explorer.
    match unsafe { GetDiskFreeSpaceExW(root, Some(&mut available), Some(&mut total), None) } {
        Ok(()) => outcome_of(total, available),
        Err(error) => failure_of(native_code(error)),
    }
}

fn outcome_of(total: u64, free: u64) -> SpaceOutcome {
    if total == 0 {
        // ERROR_INVALID_DATA: no size is no share.
        return SpaceOutcome::Failed(13);
    }
    SpaceOutcome::Known {
        total,
        free: free.min(total),
    }
}

fn failure_of(code: u32) -> SpaceOutcome {
    if code == ERROR_VOLUME_LOCKED {
        SpaceOutcome::Locked
    } else {
        SpaceOutcome::Failed(code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;
    use std::sync::mpsc::{self, Receiver};

    const PATIENCE: Duration = Duration::from_secs(10);
    const KNOWN: SpaceOutcome = SpaceOutcome::Known {
        total: 100,
        free: 25,
    };

    struct Bench {
        reader: SpaceReader,
        tx: Sender<SpaceReply>,
        rx: Receiver<SpaceReply>,
        now: Instant,
    }

    impl Bench {
        fn new(outcome: SpaceOutcome) -> Self {
            Self::with(Arc::new(move |_| outcome))
        }

        fn with(probe: SpaceProber) -> Self {
            let (tx, rx) = mpsc::channel();
            Self {
                reader: SpaceReader::with_probe(probe),
                tx,
                rx,
                now: Instant::now(),
            }
        }

        /// Maps `letters` (slot, generation, disks) and nothing else.
        fn map(&mut self, letters: &[(usize, u64, &[u32])]) {
            let mut mapped = [const { None }; 26];
            for (slot, generation, disks) in letters {
                mapped[*slot] = Some(MappedLetter {
                    generation: *generation,
                    disks,
                });
            }
            self.reader.sync(mapped, false);
        }

        /// Starts what `pulses` (disk, transfers, awake, spinning) allow.
        fn dispatch(&mut self, pulses: &[(u32, Option<Transfers>, bool, bool)]) -> usize {
            let wanted = self.reader.wanted(self.now);
            let pulses = pulses
                .iter()
                .map(|&(disk, transfers, awake, spinning)| {
                    let pulse = Pulse {
                        at: self.now,
                        transfers,
                        awake: wanted.contains(&disk).then_some(awake),
                        spinning,
                    };
                    (disk, pulse)
                })
                .collect();
            self.reader
                .dispatch(self.now, &pulses, &self.tx, |reply| reply)
        }

        fn answer(&mut self) {
            let reply = self.rx.recv_timeout(PATIENCE).unwrap();
            self.now = self.now.max(reply.finished_at);
            self.reader.apply(reply);
        }

        fn later(&mut self, by: Duration) {
            self.now += by;
        }

        fn space(&self, volume: &str) -> VolumeSpace {
            self.reader.of(&[volume.into()], self.now).remove(0)
        }
    }

    #[test]
    fn a_solid_state_disk_is_read_at_once_and_then_every_half_minute() {
        let mut bench = Bench::new(KNOWN);
        bench.map(&[(2, 1, &[0])]);
        assert_eq!(bench.space("C:").used_percent(), None);
        let ssd = [(0, Some((1, 1)), true, false)];
        assert_eq!(bench.dispatch(&ssd), 1);
        // One read at a time.
        assert_eq!(bench.dispatch(&ssd), 0);
        bench.answer();
        assert_eq!(bench.space("C:").used(), Some(75));
        assert_eq!(bench.dispatch(&ssd), 0);
        bench.later(REFRESH_EVERY - Duration::from_secs(1));
        assert!(bench.reader.wanted(bench.now).is_empty());
        bench.later(Duration::from_secs(2));
        assert_eq!(bench.reader.wanted(bench.now), HashSet::from([0]));
        assert_eq!(bench.dispatch(&ssd), 1);
    }

    #[test]
    fn a_hard_disk_is_neither_woken_nor_kept_awake() {
        let mut bench = Bench::new(KNOWN);
        bench.map(&[(3, 1, &[1])]);
        // Asleep: looked at again in a while, and nothing shows until then.
        assert_eq!(bench.dispatch(&[(1, Some((5, 5)), false, true)]), 0);
        assert!(bench.reader.wanted(bench.now).is_empty());
        assert_eq!(bench.space("D:").total, None);
        bench.later(RECHECK_AFTER);
        assert_eq!(bench.dispatch(&[(1, Some((5, 5)), true, true)]), 1);
        bench.answer();
        // The read itself caused a transfer, which must not cause another read.
        assert_eq!(bench.dispatch(&[(1, Some((6, 5)), true, true)]), 0);
        for _ in 0..5 {
            bench.later(REFRESH_EVERY);
            assert_eq!(bench.dispatch(&[(1, Some((6, 5)), true, true)]), 0);
        }
        // Asleep again it keeps what was read, whatever its counters say.
        bench.later(REFRESH_EVERY);
        assert_eq!(bench.dispatch(&[(1, Some((6, 9)), false, true)]), 0);
        assert_eq!(bench.space("D:").used(), Some(75));
        // Woken and written to by others.
        bench.later(RECHECK_AFTER);
        assert_eq!(bench.dispatch(&[(1, Some((6, 9)), true, true)]), 1);
    }

    #[test]
    fn a_volume_over_several_disks_needs_all_of_them_awake() {
        let mut bench = Bench::new(KNOWN);
        bench.map(&[(4, 1, &[1, 2])]);
        // One of them has no worker's answer.
        assert_eq!(bench.dispatch(&[(1, Some((1, 1)), true, false)]), 0);
        let both = |awake| [(1, Some((1, 1)), true, false), (2, None, awake, true)];
        assert_eq!(bench.dispatch(&both(false)), 0);
        bench.later(RECHECK_AFTER);
        assert_eq!(bench.dispatch(&both(true)), 1);
    }

    #[test]
    fn an_old_answer_about_the_disk_does_not_count() {
        let mut bench = Bench::new(KNOWN);
        bench.map(&[(2, 1, &[0])]);
        let pulse = Pulse {
            at: bench.now,
            transfers: None,
            awake: Some(true),
            spinning: false,
        };
        let late = bench.now + PULSE_FRESH + Duration::from_secs(1);
        let started = bench
            .reader
            .dispatch(late, &HashMap::from([(0, pulse)]), &bench.tx, |r| r);
        assert_eq!(started, 0);
    }

    #[test]
    fn a_letter_that_comes_has_every_letter_read_again() {
        let mut bench = Bench::new(KNOWN);
        let ssd = [(0, None, true, false), (1, None, true, false)];
        bench.map(&[(2, 1, &[0])]);
        assert_eq!(bench.dispatch(&ssd), 1);
        bench.answer();
        bench.dispatch(&ssd);
        assert!(bench.reader.wanted(bench.now).is_empty());
        bench.map(&[(2, 1, &[0]), (4, 1, &[1])]);
        assert_eq!(bench.dispatch(&ssd), 2);
        bench.answer();
        bench.answer();
        assert_eq!(bench.space("E:").used(), Some(75));
        // Another volume under the letter starts without the old one's space.
        bench.map(&[(2, 1, &[0]), (4, 2, &[1])]);
        assert_eq!(bench.space("E:").total, None);
        assert_eq!(bench.space("C:").used(), Some(75));
    }

    #[test]
    fn a_hung_volume_loses_its_figures_and_its_late_answer_is_dropped() {
        let (gate, wait) = mpsc::channel::<()>();
        let wait = Mutex::new(wait);
        let mut bench = Bench::with(Arc::new(move |letter| {
            if letter == "E:" {
                let _ = wait.lock().unwrap().recv();
            }
            KNOWN
        }));
        let ssd = [(0, None, true, false), (1, None, true, false)];
        bench.map(&[(2, 1, &[0]), (4, 1, &[1])]);
        assert_eq!(bench.dispatch(&ssd), 2);
        // The other letter does not wait for it.
        bench.answer();
        assert_eq!(bench.space("C:").used(), Some(75));
        bench.reader.letters[4].outcome = Some(KNOWN);
        assert_eq!(bench.space("E:").used(), Some(75));
        bench.later(STALE_AFTER + Duration::from_secs(1));
        assert_eq!(bench.space("E:").total, None);
        // Plugged in again, twice: no third thread on the letter.
        bench.map(&[(2, 1, &[0]), (4, 2, &[1])]);
        bench.dispatch(&ssd);
        assert_eq!(bench.reader.letters[4].in_flight, 2);
        bench.map(&[(2, 1, &[0]), (4, 3, &[1])]);
        bench.dispatch(&ssd);
        assert_eq!(bench.reader.letters[4].in_flight, 2);
        gate.send(()).unwrap();
        gate.send(()).unwrap();
        while bench.reader.letters[4].in_flight > 0 {
            bench.answer();
        }
        assert_eq!(bench.space("E:").total, None);
    }

    #[test]
    fn a_locked_or_unreadable_volume_is_never_empty() {
        assert_eq!(failure_of(0x8031_0000), SpaceOutcome::Locked);
        assert_eq!(failure_of(21), SpaceOutcome::Failed(21));
        assert_eq!(outcome_of(0, 0), SpaceOutcome::Failed(13));
        // A quota below what is in use.
        assert_eq!(
            outcome_of(100, 250),
            SpaceOutcome::Known {
                total: 100,
                free: 100
            }
        );
        for (outcome, locked) in [
            (SpaceOutcome::Locked, true),
            (SpaceOutcome::Failed(21), false),
        ] {
            let mut bench = Bench::new(outcome);
            bench.map(&[(4, 1, &[0])]);
            bench.dispatch(&[(0, None, true, false)]);
            bench.answer();
            let space = bench.space("E:");
            assert_eq!((space.locked, space.used_percent()), (locked, None));
        }
    }

    #[test]
    fn the_system_volume_answers() {
        let SpaceOutcome::Known { total, free } = read_native("C:") else {
            panic!("no space of C:");
        };
        assert!(total > 0 && free <= total);
    }
}
