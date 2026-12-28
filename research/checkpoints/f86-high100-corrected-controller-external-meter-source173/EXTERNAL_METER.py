"""Disabled-until-authorized external observer for the frozen High100 diagnostic.

The observed subprocess includes the controller's interpreter startup, worker,
Lean child, cleanup, receipt writes, and process exit. Session changes do not
escape descendant tracking. This program is not a proof or an acceptance test.
"""
import time
ENTRY_NS = time.monotonic_ns()
ENTRY_UNIX_NS = time.time_ns()

from pathlib import Path
from decimal import Decimal
import ctypes
import errno
import hashlib
import json
import os
import resource
import select
import signal
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
GATE = ROOT / 'ROOT_METER_AUTHORITY.json'
PUBLICATION = ROOT / 'METER_PRELAUNCH_PUBLICATION.json'
OUT = ROOT / 'external_meter_one'
SECOND = 1_000_000_000
CANCEL_NS = ENTRY_NS + 19 * SECOND
DEADLINE_NS = ENTRY_NS + 20 * SECOND
EMERGENCY_CLEANUP_NS = ENTRY_NS + 22 * SECOND
PRIOR = Decimal('1177.128410577997596')
RESIDUAL = Decimal('22.871589422002404')
RESERVATION = Decimal('20')
CONTROLLER_SHA256 = 'c3a7767c1f06766a7bd4f3f59270f0080a2f38b8ef157914d03344bc2b59f398'
TASK = 'p196-f86-original17-same-witness-six-high100-attachment'


class ExternalDeadline(Exception):
    pass


def now():
    return {'monotonic_ns': time.monotonic_ns(), 'unix_ns': time.time_ns()}


def read_json(path):
    return json.loads(Path(path).read_text())


def pin(path):
    path = Path(path)
    first = path.stat()
    data = path.read_bytes()
    last = path.stat()
    assert (first.st_dev, first.st_ino, first.st_size, first.st_mtime_ns, first.st_ctime_ns) == (
        last.st_dev, last.st_ino, last.st_size, last.st_mtime_ns, last.st_ctime_ns)
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}


def durable(path, value):
    data = (json.dumps(value, indent=2) + '\n').encode()
    fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, 'wb', closefd=False) as stream:
            stream.write(data)
            stream.flush()
            os.fsync(fd)
    finally:
        os.close(fd)
    dfd = os.open(str(Path(path).parent), os.O_DIRECTORY)
    try:
        os.fsync(dfd)
    finally:
        os.close(dfd)


def checked_gate():
    gate = read_json(GATE)
    publication = read_json(PUBLICATION)
    assert gate['meter_launch_enabled'] is True
    assert gate['root_current_review_complete'] is True
    assert gate['manager365_coordination_complete'] is True
    assert gate['agent'] == 468 and gate['fence'] == 3
    task = gate['task']
    assert task['taskId'] == TASK and task['agentNumber'] == 468
    assert task['owner'] == 'bowen' and task['status'] == 'active' and task['fence'] == 3
    assert task['expiresAt'] > time.time_ns() // 1_000_000
    assert gate['prior_consumed_seconds'] == str(PRIOR)
    assert gate['remaining_before_seconds'] == str(RESIDUAL)
    assert gate['reservation_seconds'] == '20'
    assert gate['new_lean_processes_allowed'] == 1
    assert gate['source_compile_allowed'] is False
    assert gate['official_replay_allowed'] is False
    assert gate['canonical_admission_allowed'] is False
    assert gate['cost_reset'] is False
    assert gate['meter_measurement_scope_reviewed'] is True
    assert pin(ROOT / 'EXTERNAL_LAUNCH_SPEC.json') == gate['launch_spec'] == publication['launch_spec']
    assert publication['status'] == 'PASS_COMPLETE_ENABLED_METER_READBACK'
    assert publication['commit'] and publication['observer_prelaunch_commit']
    assert pin(__file__) == publication['meter'] == gate['meter']
    assert pin(GATE) == publication['authority']
    inner = Path(gate['controller_root']).resolve()
    controller = inner / 'EXTERNAL_OBSERVER.py'
    assert pin(controller) == gate['observer'] == publication['observer']
    assert gate['observer']['sha256'] == CONTROLLER_SHA256
    inner_pub = read_json(inner / 'EXTERNAL_PRELAUNCH_PUBLICATION.json')
    assert inner_pub['status'] == 'PASS_COMPLETE_ENABLED_EXTERNAL_READBACK'
    assert inner_pub['commit'] == publication['observer_prelaunch_commit']
    assert pin(inner / 'EXTERNAL_PRELAUNCH_PUBLICATION.json') == publication['observer_prelaunch_record']
    assert not (inner / 'external_attempt_one').exists() and not OUT.exists()
    assert 1 in os.sched_getaffinity(0)
    assert hasattr(os, 'pidfd_open') and hasattr(signal, 'pidfd_send_signal')
    return gate, publication, inner, controller


def proc_record(pid):
    data = Path('/proc') / str(pid) / 'stat'
    fields = data.read_text().rsplit(')', 1)[1].split()
    return {'pid': pid, 'ppid': int(fields[1]), 'start_ticks': int(fields[19])}


def children(pid):
    found = set()
    try:
        tids = list((Path('/proc') / str(pid) / 'task').iterdir())
    except FileNotFoundError:
        return found
    for tid in tids:
        try:
            found.update(int(x) for x in (tid / 'children').read_text().split())
        except FileNotFoundError:
            pass
    return found


def main():
    report = {'schema': 1, 'status': 'EXTERNAL_DIAGNOSTIC_INCOMPLETE',
              'entry': {'monotonic_ns': ENTRY_NS, 'unix_ns': ENTRY_UNIX_NS},
              'cancel_monotonic_ns': CANCEL_NS, 'deadline_monotonic_ns': DEADLINE_NS,
              'emergency_cleanup_monotonic_ns': EMERGENCY_CLEANUP_NS,
              'reservation_seconds': '20', 'prior_consumed_seconds': str(PRIOR),
              'remaining_before_seconds': str(RESIDUAL), 'native_acceptance': False,
              'canonical_admission': False, 'cost_reset': False, 'P196': 'UNDECIDED'}
    me = os.getpid()
    known = {}
    exits = {}
    process = None
    owned = False
    control_launched = False
    last_echild = False

    def deadline_handler(signum, frame):
        raise ExternalDeadline('External twenty-second deadline reached')

    def observe_tree():
        queue = [me]
        visited = set()
        while queue:
            parent = queue.pop()
            if parent in visited:
                continue
            visited.add(parent)
            for pid in children(parent):
                if pid == me:
                    raise RuntimeError('Descendant traversal reached observer')
                try:
                    before = proc_record(pid)
                    if before['ppid'] != parent:
                        continue
                    previous = known.get(pid)
                    if previous is None or previous['start_ticks'] != before['start_ticks']:
                        fd = os.pidfd_open(pid, 0)
                        after = proc_record(pid)
                        if before != after:
                            os.close(fd)
                            continue
                        if previous is not None:
                            os.close(previous['fd'])
                        known[pid] = {**after, 'fd': fd}
                    queue.append(pid)
                except ProcessLookupError:
                    pass
                except FileNotFoundError:
                    pass

    def send_all(sig):
        for item in list(known.values()):
            try:
                signal.pidfd_send_signal(item['fd'], sig, None, 0)
            except ProcessLookupError:
                pass

    def reap():
        nonlocal last_echild
        last_echild = False
        while True:
            try:
                pid, status = os.waitpid(-1, os.WNOHANG)
            except ChildProcessError:
                last_echild = True
                return
            except InterruptedError:
                continue
            if pid == 0:
                return
            exits[pid] = os.waitstatus_to_exitcode(status)
            if process is not None and pid == process.pid:
                process.returncode = exits[pid]

    def all_known_exited():
        return all(bool(select.select([item['fd']], [], [], 0)[0]) for item in known.values())

    signal.signal(signal.SIGALRM, deadline_handler)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, (DEADLINE_NS - time.monotonic_ns()) / SECOND))
    try:
        gate, publication, inner, controller = checked_gate()
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.prctl(36, 1, 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), 'PR_SET_CHILD_SUBREAPER')
        enabled = ctypes.c_int(0)
        if libc.prctl(37, ctypes.byref(enabled), 0, 0, 0) != 0 or enabled.value != 1:
            raise RuntimeError('Subreaper state was not established')
        report['subreaper_active'] = True
        report['pidfd_identity_checks'] = True
        OUT.mkdir()
        owned = True
        os.sched_setaffinity(0, {1})
        resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
        resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
        resource.setrlimit(resource.RLIMIT_FSIZE, (67108864, 67108864))
        durable(OUT / 'ACTIVATION_CONSUMED.json', {'authority': pin(GATE),
                'external_prelaunch': publication['commit'],
                'inner_prelaunch': publication['observer_prelaunch_commit'], 'entry': report['entry']})
        assert time.monotonic_ns() < CANCEL_NS
        log = os.open(str(OUT / 'OBSERVER_PROCESS.log'), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            if time.monotonic_ns() >= CANCEL_NS:
                raise ExternalDeadline('External launch setup exhausted the cancellation window; no controller spawn')
            assert gate['task']['expiresAt'] > time.time_ns() // 1_000_000
            report['controller_launch_begin'] = now()
            control_launched = True
            process = subprocess.Popen([sys.executable, str(controller)], cwd=inner,
                                       stdout=log, stderr=subprocess.STDOUT,
                                       start_new_session=True, close_fds=True)
            report['controller_pid'] = process.pid
            report['controller_launch_returned'] = now()
        finally:
            os.close(log)
        while time.monotonic_ns() < CANCEL_NS:
            observe_tree()
            reap()
            if last_echild:
                break
            if process.pid in exits:
                report['controller_exited_with_descendants_remaining'] = True
                break
            time.sleep(min(0.02, max(0, (CANCEL_NS - time.monotonic_ns()) / SECOND)))
    except BaseException as exc:
        report['error'] = {'type': type(exc).__name__, 'message': str(exc)}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        report['cleanup_begin'] = now()
        try:
            while time.monotonic_ns() < EMERGENCY_CLEANUP_NS:
                observe_tree()
                send_all(signal.SIGSTOP)
                observe_tree()
                send_all(signal.SIGKILL)
                reap()
                if last_echild and all_known_exited():
                    break
                time.sleep(0.002)
            observe_tree()
            send_all(signal.SIGKILL)
            reap()
            report['no_children_waitpid_echild'] = last_echild
            report['all_known_processes_exited'] = all_known_exited()
            report['all_descendants_reaped'] = last_echild and report['all_known_processes_exited']
        except BaseException as exc:
            report['cleanup_error'] = {'type': type(exc).__name__, 'message': str(exc)}
            report['all_descendants_reaped'] = False
        report['complete_process_observation'] = now()
        report['observed_processes'] = [{k: v for k, v in x.items() if k != 'fd'} for x in known.values()]
        report['reaped_returncodes'] = exits
        report['controller_returncode'] = None if process is None else exits.get(process.pid)
        report['controller_launch_attempted'] = control_launched
        if control_launched:
            span = Decimal(report['complete_process_observation']['monotonic_ns'] -
                           report['controller_launch_begin']['monotonic_ns']) / Decimal(SECOND)
            report['controller_complete_envelope_seconds'] = str(span)
            report['controller_envelope_complete'] = bool(report['all_descendants_reaped'])
        elapsed = Decimal(report['complete_process_observation']['monotonic_ns'] - ENTRY_NS) / Decimal(SECOND)
        report['observer_elapsed_through_process_completion_seconds'] = str(elapsed)
        report['provisional_debit_seconds'] = str(max(RESERVATION, elapsed))
        report['provisional_total_seconds'] = str(PRIOR + max(RESERVATION, elapsed))
        report['twenty_second_target_met_at_process_completion'] = elapsed <= RESERVATION
        report['original_ceiling_met_at_process_completion'] = max(RESERVATION, elapsed) <= RESIDUAL
        report['meter_final_record_is_post_measurement_DATA'] = True
        report['final_observer_receipt_write_and_return_are_not_asserted_zero'] = True
        report['receipt_scope'] = 'This meter times the complete observer subprocess. Meter startup before ENTRY_NS, final meter DATA writes and return remain outside that subprocess interval, are not asserted zero, and require explicit review of the measurement boundary.'
        if report.get('all_descendants_reaped') and report.get('controller_returncode') == 0 and elapsed <= RESERVATION and 'error' not in report:
            report['status'] = 'EXTERNAL_PROCESS_CUSTODY_COMPLETE_DIAGNOSTIC_NOT_ACCEPTED'
        if owned:
            durable(OUT / 'EXTERNAL_METER_RECEIPT.json', report)
        for item in known.values():
            os.close(item['fd'])
    print(json.dumps({'status': report['status'], 'all_descendants_reaped': report.get('all_descendants_reaped', False),
                      'native_acceptance': False, 'P196': 'UNDECIDED'}), flush=True)
    return 0 if report['status'] == 'EXTERNAL_PROCESS_CUSTODY_COMPLETE_DIAGNOSTIC_NOT_ACCEPTED' else 3


if __name__ == '__main__':
    raise SystemExit(main())
