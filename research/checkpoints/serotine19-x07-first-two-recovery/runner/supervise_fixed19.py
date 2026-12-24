#!/usr/bin/env python3
"""Independent Linux subreaper guard for the fixed19 recovery, never a proof gate.

The driver and its native stages may create separate process groups. This guard
owns their descendant tree, retains the driver's actual wait status, and cleans
those groups even if the driver exits or is killed before its own cleanup runs.
"""
from __future__ import annotations
import argparse, ctypes, hashlib, json, os, signal, subprocess, sys, time
from pathlib import Path

WALL_SECONDS = 1200
TERM_AT = 1190
KILL_AT = 1195
PR_SET_CHILD_SUBREAPER = 36


def process_row(pid):
    try:
        raw = Path('/proc', str(pid), 'stat').read_text()
        fields = raw[raw.rfind(')') + 2:].split()
        return {'pid': pid, 'ppid': int(fields[1]), 'pgrp': int(fields[2]),
                'starttime': int(fields[19]), 'state': fields[0]}
    except (FileNotFoundError, ProcessLookupError, PermissionError):
        return None


def descendants(owner):
    rows = {}
    for item in Path('/proc').iterdir():
        if item.name.isdecimal():
            row = process_row(int(item.name))
            if row is not None:
                rows[row['pid']] = row
    owned = {owner}
    while True:
        added = {pid for pid, row in rows.items() if row['ppid'] in owned} - owned
        if not added:
            break
        owned.update(added)
    return {pid: rows[pid] for pid in owned - {owner} if pid in rows}


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--output', required=True)
    known, _ = parser.parse_known_args()
    output = Path(known.output).absolute()
    guard = output.with_name(output.name + '.guard.json')
    if guard.exists() or guard.is_symlink() or not guard.parent.is_dir():
        raise RuntimeError('Use a fresh guard receipt under an existing output parent')
    owner = os.getpid()
    process = None
    received = []
    reaped = []
    notified = set()
    receipt = {'schema': 'serotine19-fixed19-process-supervisor-v1',
               'status': 'STARTING', 'proof_acceptance': False,
               'supervisor_pid': owner, 'aggregate_wall_seconds': WALL_SECONDS,
               'term_at_seconds': TERM_AT, 'kill_at_seconds': KILL_AT,
               'signals': [], 'reaped': reaped, 'received_signals': received,
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

    def save():
        receipt['elapsed_seconds'] = round(time.monotonic() - started, 6)
        pending = guard.with_name(guard.name + '.pending')
        with pending.open('w') as stream:
            json.dump(receipt, stream, indent=2); stream.write('\n')
            stream.flush(); os.fsync(stream.fileno())
        os.replace(pending, guard)

    def reap():
        while True:
            try:
                pid, status = os.waitpid(-1, os.WNOHANG)
            except ChildProcessError:
                return
            if pid == 0:
                return
            code = os.waitstatus_to_exitcode(status)
            reaped.append({'pid': pid, 'returncode': code})
            if process is not None and pid == process.pid:
                # Popen.poll() must never replace a previously reaped failure by 0.
                process.returncode = code

    def signal_owned(sig):
        rows = descendants(owner)
        for pid, row in rows.items():
            current = process_row(pid)
            if current is None or (current['starttime'], current['pgrp']) != (row['starttime'], row['pgrp']):
                continue
            group = row['pgrp']
            if group <= 1 or group == os.getpgrp():
                raise RuntimeError('Refusing to signal a non-owned or supervisor process group')
            key = (int(sig), group, pid, row['starttime'])
            if key in notified:
                continue
            # This identity is an observed descendant, never a name-based match.
            try:
                os.killpg(group, sig)
            except ProcessLookupError:
                continue
            notified.add(key)
            receipt['signals'].append({'signal': int(sig), 'pgrp': group,
                                       'witness_pid': pid, 'witness_starttime': row['starttime']})
        return rows

    def request_stop(signum, frame):
        received.append(signum)

    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    save()
    stop_reason = None
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.prctl(PR_SET_CHILD_SUBREAPER, ctypes.c_ulong(1), 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), 'Cannot establish child-subreaper ownership')
        receipt['subreaper_enabled'] = True
        driver = Path(__file__).with_name('restore_fixed19.py')
        command = [sys.executable, '-B', str(driver), *sys.argv[1:]]
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, start_new_session=True)
        receipt.update(status='SUPERVISING', driver_pid=process.pid,
                       driver_source_sha256=hashlib.sha256(driver.read_bytes()).hexdigest())
        save()
        while True:
            reap()
            if process.returncode is not None:
                stop_reason = 'DRIVER_EXITED'
                break
            if received:
                stop_reason = 'SUPERVISOR_INTERRUPTED'
                break
            if time.monotonic() - started >= TERM_AT:
                stop_reason = 'AGGREGATE_DEADLINE'
                break
            time.sleep(0.1)
    except BaseException as error:
        stop_reason = 'SUPERVISOR_ERROR'
        receipt['error'] = {'type': type(error).__name__, 'message': str(error)}
    finally:
        receipt['stop_reason'] = stop_reason
        before = descendants(owner)
        receipt['descendants_at_cleanup'] = list(before.values())
        # A normal driver exit must leave no running native descendants.
        unexpected_live = stop_reason == 'DRIVER_EXITED' and any(r['state'] != 'Z' for r in before.values())
        cleanup_started = time.monotonic()
        kill_deadline = min(started + KILL_AT, cleanup_started + 5)
        cleanup_deadline = min(started + WALL_SECONDS - 0.25, cleanup_started + 10)
        while True:
            reap()
            remaining = descendants(owner)
            if not remaining:
                break
            signal_owned(signal.SIGKILL if time.monotonic() >= kill_deadline else signal.SIGTERM)
            if time.monotonic() >= cleanup_deadline:
                break
            time.sleep(0.05)
        reap()
        remaining = descendants(owner)
        receipt.update(driver_returncode=None if process is None else process.returncode,
                       cleanup='REAPED' if not remaining else 'FAILED',
                       remaining_owned_processes=list(remaining.values()),
                       unexpected_live_descendants_after_driver_exit=unexpected_live)
        passed = (stop_reason == 'DRIVER_EXITED' and process is not None
                  and process.returncode == 0 and not received and not remaining
                  and not unexpected_live and time.monotonic() - started < WALL_SECONDS)
        receipt['status'] = 'GUARD_PASSED' if passed else 'GUARD_FAILED'
        save()
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
