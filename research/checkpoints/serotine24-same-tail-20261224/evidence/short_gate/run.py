#!/usr/bin/env python3
"""Prepare, or explicitly run, the frozen three-target short gate.

No compilation and no Base stages. Default preparation launches no native
process. --run --slot-receipt EVENT enables only missing exact replay/audit
stages, in Bridge -> FullWidthBorderCounterexample -> SuffixStateAmbiguity
order, with one shared sixty-second monotonic deadline and 2 GiB per child.
"""
import argparse
import contextlib
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = ROOT / 'evidence/short_gate'
OVERLAY = ROOT / 'object_overlay'
BASELINE = ROOT / 'evidence/runtime_recovery/original_prepared.json'
BASELINE_SHA = 'c1526485861b44d14f369b21408137385f2a0b3f2cf743973bec54af3e5b1a00'
SYSROOT = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain')
LEAN = SYSROOT / 'bin/lean'
CHECKER = SYSROOT.parent / 'checker/.lake/build/bin/lean4checker'
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
MEMORY = 2 * 1024 ** 3
BUDGET = 60.0
SCHEMA = 'p196-frozen-short-gate-v1'
ORDER = ['EightBulkCompleteWidthBridge', 'EightBulkFullWidthBorderCounterexample', 'EightBulkSuffixStateAmbiguity']
PINS = {
    'EightBulkCompleteWidthBridge': ('2aacc33c4b58b73e09e89ae6a2ecbdce8c8550dcf192ccb18df210e3c6e59223',
                                     'f523aa7ad9f381808520762f3986bde9cf8f92954837f2307139474269fec227'),
    'EightBulkFullWidthBorderCounterexample': ('16768df2828345de638f9a353f2a5ee9a4cd00e292a95e0f304873e84f05244b',
                                              '7f6a0b8775c05785f57e6bbcab70fc2883f3515856e6a91ac270a1be87c128e1'),
    'EightBulkSuffixStateAmbiguity': ('90431616b2c7dd77af393a62c4965c62b38029f61b75b84a08a1cf5d9efaeb54',
                                     'b98ecbac33e1d10dae2f404cede282bc0d7e611f711245defa6cbd29e539d95e'),
}
RUNTIME = {'lean': str(LEAN), 'lean_sha256': LEAN_SHA, 'checker': str(CHECKER),
           'checker_sha256': CHECKER_SHA, 'sysroot': str(SYSROOT)}
ENV = {'LEAN_PATH': str(OVERLAY), 'LEAN_SYSROOT': str(SYSROOT), 'LEAN_NUM_THREADS': '1',
       'OMP_NUM_THREADS': '1', 'PATH': str(LEAN.parent) + ':/usr/bin:/bin',
       'LD_LIBRARY_PATH': str(SYSROOT / 'lib/lean') + ':' + str(SYSROOT / 'lib')}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SEARCH = [OUT, ROOT / 'evidence/final_gate', ROOT / 'evidence/new_gate',
          Path('/tmp/p196-r24-gate-prep-a2x57y0o/final_gate'), ROOT / 'evidence/runtime_recovery/final_gate']


class GateError(RuntimeError):
    pass


def need(condition, message):
    if not condition:
        raise GateError(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def save(path, value):
    path = Path(path)
    need(path.resolve().is_relative_to(OUT.resolve()), 'Write outside short gate directory')
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(canonical(value))
        stream.flush()
        os.fsync(stream.fileno())


def snapshot_inputs(baseline):
    files = {}

    def add(path, expected):
        need(sha(path) == expected, 'Exact input hash mismatch: ' + str(path))
        files[str(path)] = expected

    add(BASELINE, BASELINE_SHA)
    add(LEAN, LEAN_SHA)
    add(CHECKER, CHECKER_SHA)
    for item in baseline['accepted_imports']:
        module_path = OVERLAY.joinpath(*item['module'].split('.'))
        for kind, suffix in [('source', '.lean'), ('object', '.olean')]:
            add(item[kind], item[kind + '_sha256'])
            add(module_path.with_suffix(suffix), item[kind + '_sha256'])
        observed = re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)', Path(item['source']).read_text(), re.M)
        need(observed == item['imports'], 'Accepted import header differs: ' + item['module'])
    for item in baseline['targets'].values():
        add(item['source'], item['source_sha256'])
        add(item['object'], item['object_sha256'])
        for suffix, kind in [('.lean', 'source'), ('.olean', 'object')]:
            add(OVERLAY.joinpath(*item['module'].split('.')).with_suffix(suffix), item[kind + '_sha256'])
    return {'files': dict(sorted(files.items())), 'accepted_import_count': len(baseline['accepted_imports']),
            'environment': ENV}


def audit_text(target, symbols):
    return 'import ' + target['module'] + '\nset_option Elab.async false\n' + ''.join(
        '#print axioms ' + symbol + '\n' for symbol in symbols)


def parse_axioms(text, symbols):
    pairs = [(match[1], [s.strip() for s in (match[2] or '').split(',') if s.strip()])
             for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)]
    need(len(pairs) == len(symbols) and len(dict(pairs)) == len(pairs) and
         set(dict(pairs)) == set(symbols), 'Missing, extra, or duplicate axiom endpoints')
    need(all(set(values) <= ALLOWED for _, values in pairs), 'Unapproved axiom dependency')
    return dict(pairs)


def exact_evidence(original, receipt, expected):
    original = Path(original)
    for path in [original, receipt.parent / original.name, receipt.parent / 'audits' / original.name]:
        if path.is_file() and sha(path) == expected:
            return path
    raise GateError('Missing exact evidence: ' + str(original))


def specs(target):
    return [('replay', [], None)] + [('audit', target['endpoints'][i:i + 3], i // 3)
                                   for i in range(0, len(target['endpoints']), 3)]


def prefix(target, kind, group):
    return kind + '-' + target['module'].split('.')[-1] + (f'-group{group:02}' if kind == 'audit' else '')


def verify_receipt(path, target, kind, symbols, current_inputs):
    record = read(path)
    need(record.get('status') == 'PASS' and type(record.get('returncode')) is int and
         record['returncode'] == 0 and record.get('timed_out') is False, 'Not completed exit-zero PASS')
    need(record.get('module') == target['module'] and record.get('stage') == kind and record.get('symbols') == symbols,
         'Requested module/stage/endpoints differ')
    for side in ['before', 'after']:
        need(record.get('source_' + side + '_sha256') == target['source_sha256'], 'Source binding differs')
        need(record.get('object_' + side + '_sha256') == target['object_sha256'], 'Object binding differs')
    runtime = record.get('toolchain', {})
    need(runtime.get('lean_sha256') == LEAN_SHA and runtime.get('checker_sha256') == CHECKER_SHA,
         'Accepted runtime hashes differ')
    need(record.get('slot_receipt'), 'Missing slot receipt')
    log = exact_evidence(record['log'], path, record['log_sha256'])
    command = record.get('command', [])
    if kind == 'replay':
        need(len(command) == 2 and Path(command[0]).name == 'lean4checker' and command[1] == target['module'],
             'Replay command differs from exact official module replay')
    else:
        need(0 < len(symbols) <= 3, 'Audit group exceeds three endpoints')
        need(len(command) == 4 and Path(command[0]).name == 'lean' and
             command[1:3] == ['-j1', '-DwarningAsError=true'], 'Audit command differs')
        audit = exact_evidence(record['audit_source'], path, record['audit_source_sha256'])
        need(audit.read_text() == audit_text(target, symbols), 'Imported audit source differs')
        need(parse_axioms(log.read_text(), symbols) == record.get('axioms'), 'Axiom receipt disagrees with log')
    if record.get('schema') == SCHEMA:
        need(record.get('execution_error') is None and record.get('native_processes_started') == 1 and
             record.get('child_pid', 0) > 0, 'Missing actual child exit/PID evidence')
        need(record.get('deadline_overrun') is False and
             record['child_collected_monotonic'] <= record['aggregate_deadline_monotonic'],
             'Completed short stage exceeded the recorded aggregate deadline')
        need(record['limits']['address_space_bytes'] == MEMORY and record['aggregate_budget_seconds'] == BUDGET and
             len(record['one_cpu_affinity']) == 1 and record['environment'] == ENV, 'Short-run resource binding differs')
        for field in ['inputs_before', 'inputs_after', 'started_receipt', 'child_receipt']:
            need(sha(record[field]['path']) == record[field]['sha256'], 'Short receipt evidence hash differs: ' + field)
        need(read(record['inputs_before']['path']) == read(record['inputs_after']['path']) == current_inputs,
             'Completed short stage input context is no longer exact')
        started, child = read(record['started_receipt']['path']), read(record['child_receipt']['path'])
        for field in ['module', 'stage', 'symbols', 'command', 'slot_receipt', 'limits', 'environment',
                      'source_before_sha256', 'object_before_sha256', 'inputs_before']:
            need(started.get(field) == record.get(field), 'Started/final record mismatch: ' + field)
        need(child['pid'] == record['child_pid'] and child['started_sha256'] == record['started_receipt']['sha256'],
             'Actual child PID record differs')
    return {'receipt': str(path), 'sha256': sha(path), 'log': str(log), 'log_sha256': sha(log)}


def reusable(target, kind, symbols, group, inputs):
    exact = []
    for directory in SEARCH:
        for path in sorted(directory.glob(prefix(target, kind, group) + '-*.json')):
            if path.name.endswith(('.started.json', '.child.json', '.before.json', '.after.json')):
                continue
            record = read(path)
            if record.get('status') != 'PASS':
                continue
            # A claimed accepted exact stage with damaged evidence must not be rerun.
            if record.get('module') == target['module'] and record.get('stage') == kind and record.get('symbols') == symbols:
                exact.append(verify_receipt(path, target, kind, symbols, inputs))
    return exact[0] if exact else None


def unknown_attempts():
    for path in OUT.glob('*.started.json'):
        final = Path(str(path).replace('.started.json', '.json'))
        need(final.is_file(), 'Unresolved native attempt: ' + str(path))
        record = read(final)
        if record.get('native_processes_started') == 1:
            need(type(record.get('returncode')) is int, 'Missing observed child exit: ' + str(final))


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'audits').mkdir(exist_ok=True)
    (OUT / 'plans').mkdir(exist_ok=True)
    (OUT / 'invocations').mkdir(exist_ok=True)
    need(sha(BASELINE) == BASELINE_SHA, 'Frozen baseline manifest differs')
    baseline = read(BASELINE)
    need(len(baseline['accepted_imports']) == 102, 'Frozen accepted import inventory differs')
    targets = {name: baseline['targets'][name] for name in ORDER}
    for name, target in targets.items():
        need((target['source_sha256'], target['object_sha256']) == PINS[name], 'Frozen target pins differ: ' + name)
        need(target['module'] == 'P196.NeutralNineCap.' + name, 'Frozen target module differs')
        printed = ['NeutralNineCap.' + name + '.' + symbol for symbol in
                   re.findall(r'^#print axioms (\S+)', Path(target['source']).read_text(), re.M)]
        need(printed == target['endpoints'], 'Frozen endpoint inventory differs')
        descendant = OVERLAY.joinpath(*target['module'].split('.'))
        need(not descendant.exists() or not any(descendant.rglob('*.olean')), 'Checker would replay descendant modules')
    inputs = snapshot_inputs(baseline)
    unknown_attempts()
    stages = []
    for name in ORDER:
        target = targets[name]
        for kind, symbols, group in specs(target):
            reused = reusable(target, kind, symbols, group, inputs)
            stages.append({'module': target['module'], 'stage': kind, 'symbols': symbols, 'group': group,
                           'status': 'REUSED_EXACT_SUCCESS' if reused else 'MISSING', 'reused': reused})
    plan = {'schema': SCHEMA, 'status': 'PREPARED_NO_NATIVE_PROCESS', 'native_processes_launched': 0,
            'module_order': ORDER, 'targets': targets, 'stages': stages, 'toolchain': RUNTIME,
            'environment': ENV, 'address_space_bytes': MEMORY, 'aggregate_budget_seconds': BUDGET,
            'deadline_policy': 'One monotonic deadline for the complete explicit invocation; each child receives only remaining time',
            'compile_stages': 0, 'base_replay_or_audit_stages': 0, 'allowed_axioms': sorted(ALLOWED),
            'baseline_manifest': {'path': str(BASELINE), 'sha256': BASELINE_SHA},
            'input_snapshot_sha256': hashlib.sha256(canonical(inputs)).hexdigest(), 'controller_sha256': sha(__file__)}
    digest = hashlib.sha256(canonical(plan)).hexdigest()
    immutable = OUT / 'plans' / ('prepared-' + digest + '.json')
    if not immutable.exists():
        save(immutable, plan)
    temporary = OUT / ('prepared.json.tmp-' + str(os.getpid()))
    save(temporary, plan)
    os.replace(temporary, OUT / 'prepared.json')
    return plan, baseline, inputs


def remaining(deadline):
    seconds = deadline - time.monotonic()
    need(seconds > 0, 'Aggregate sixty-second deadline exhausted')
    return seconds


def limits(cpu, cpu_seconds):
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
    os.sched_setaffinity(0, {cpu})


def kill_and_collect(proc):
    if proc.poll() is None:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    return proc.wait()


def stage(plan, baseline, target, kind, symbols, group, slot, deadline, aggregate_start):
    remaining(deadline)
    before = snapshot_inputs(baseline)
    reused = reusable(target, kind, symbols, group, before)
    if reused:
        print(json.dumps({'status': 'REUSED_EXACT_SUCCESS', 'module': target['module'], 'stage': kind, **reused}), flush=True)
        return reused
    unknown_attempts()
    stem_prefix, number = prefix(target, kind, group), 1
    while list(OUT.glob(stem_prefix + f'-attempt{number:03}.*')):
        number += 1
    stem = stem_prefix + f'-attempt{number:03}'
    before_path, after_path = OUT / (stem + '.before.json'), OUT / (stem + '.after.json')
    save(before_path, before)
    audit = None
    if kind == 'replay':
        command = [str(CHECKER), target['module']]
    else:
        audit = OUT / 'audits' / (stem + '.lean')
        with audit.open('x') as stream:
            stream.write(audit_text(target, symbols))
        command = [str(LEAN), '-j1', '-DwarningAsError=true', str(audit)]
    available = sorted(os.sched_getaffinity(0))
    need(available, 'No CPU available')
    cpu = available[0]
    time_left = remaining(deadline)
    cpu_seconds = max(1, math.ceil(time_left))
    record = {'schema': SCHEMA, 'status': 'STARTED_NOT_ACCEPTED', 'module': target['module'], 'stage': kind,
              'symbols': symbols, 'group': group, 'command': command, 'cwd': str(ROOT / 'proof'),
              'slot_receipt': slot, 'toolchain': RUNTIME, 'environment': ENV,
              'limits': {'address_space_bytes': MEMORY, 'cpu_seconds': cpu_seconds, 'threads': 1},
              'one_cpu_affinity': [cpu], 'aggregate_budget_seconds': BUDGET,
              'aggregate_start_monotonic': aggregate_start, 'aggregate_deadline_monotonic': deadline,
              'remaining_wall_seconds_at_preparation': time_left,
              'source': target['source'], 'object': target['object'],
              'source_before_sha256': sha(target['source']), 'object_before_sha256': sha(target['object']),
              'inputs_before': {'path': str(before_path), 'sha256': sha(before_path)},
              'audit_source': str(audit) if audit else None, 'audit_source_sha256': sha(audit) if audit else None,
              'started_unix': time.time(), 'started_monotonic': time.monotonic(), 'native_processes_started': 0}
    started, final, log = OUT / (stem + '.started.json'), OUT / (stem + '.json'), OUT / (stem + '.log')
    save(started, record)
    environment = os.environ.copy()
    for name in ['LD_PRELOAD', 'DYLD_INSERT_LIBRARIES', 'LEAN_OPTS', 'LEAN_SRC_PATH']:
        environment.pop(name, None)
    environment.update(ENV)
    proc, timed_out, execution_error, returncode = None, False, None, None
    with log.open('xb') as output:
        try:
            record['remaining_wall_seconds_at_launch'] = remaining(deadline)
            proc = subprocess.Popen(command, cwd=ROOT / 'proof', env=environment, stdin=subprocess.DEVNULL,
                                    stdout=output, stderr=subprocess.STDOUT, start_new_session=True,
                                    preexec_fn=lambda: limits(cpu, cpu_seconds), close_fds=True)
            record.update(child_pid=proc.pid, native_processes_started=1, child_started_unix=time.time(),
                          child_started_monotonic=time.monotonic())
            child_path = OUT / (stem + '.child.json')
            save(child_path, {'pid': proc.pid, 'process_group': proc.pid, 'started_sha256': sha(started),
                              'started_unix': record['child_started_unix']})
            record['child_receipt'] = {'path': str(child_path), 'sha256': sha(child_path)}
            print(json.dumps({'status': 'RUNNING', 'module': target['module'], 'stage': kind,
                              'pid': proc.pid, 'log': str(log)}), flush=True)
            # Compute remaining time AFTER Popen, receipt writes, and logging.
            timeout = max(0.0, deadline - time.monotonic())
            record['actual_wait_timeout_seconds'] = timeout
            try:
                returncode = proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                returncode = kill_and_collect(proc)
        except BaseException as error:
            execution_error = type(error).__name__ + ': ' + str(error)
            if proc is not None:
                returncode = kill_and_collect(proc)
    record.update(returncode=returncode, timed_out=timed_out, execution_error=execution_error,
                  child_collected_unix=time.time(), child_collected_monotonic=time.monotonic(),
                  log=str(log), log_sha256=sha(log), started_receipt={'path': str(started), 'sha256': sha(started)})
    record['deadline_overrun'] = record['child_collected_monotonic'] > deadline
    passed = returncode == 0 and not timed_out and execution_error is None and not record['deadline_overrun']
    errors = []
    try:
        after = snapshot_inputs(baseline)
        save(after_path, after)
        need(after == before, 'Frozen source/object/import bytes changed during native stage')
        record.update(source_after_sha256=sha(target['source']), object_after_sha256=sha(target['object']))
        if kind == 'audit':
            need(sha(audit) == record['audit_source_sha256'], 'Audit source changed')
            record['axioms'] = parse_axioms(log.read_text(), symbols)
    except (GateError, OSError, UnicodeError) as error:
        passed = False
        errors.append(str(error))
        if not after_path.exists():
            save(after_path, {'status': 'UNAVAILABLE', 'error': str(error)})
    record.update(status='PASS' if passed else 'FAILED_OR_INCOMPLETE', verification_errors=errors,
                  inputs_after={'path': str(after_path), 'sha256': sha(after_path)},
                  completed_unix=time.time(), completed_monotonic=time.monotonic())
    record['elapsed_seconds'] = record['completed_monotonic'] - record['started_monotonic']
    record['aggregate_elapsed_seconds'] = record['completed_monotonic'] - aggregate_start
    record['postcheck_deadline_overrun'] = record['completed_monotonic'] > deadline
    save(final, record)
    print(json.dumps({'status': record['status'], 'module': target['module'], 'stage': kind,
                      'returncode': returncode, 'receipt': str(final),
                      'aggregate_elapsed_seconds': record['aggregate_elapsed_seconds']}), flush=True)
    need(passed, 'First failed stage preserved; short gate stopped: ' + str(final))
    return verify_receipt(final, target, kind, symbols, before)


def run(plan, baseline, slot, aggregate_start, deadline):
    number = 1
    while (OUT / 'invocations' / f'attempt{number:03}.started.json').exists():
        number += 1
    stem = OUT / 'invocations' / f'attempt{number:03}'
    record = {'schema': SCHEMA, 'status': 'REQUESTED_NOT_ACCEPTED', 'slot_receipt': slot,
              'started_unix': time.time(), 'aggregate_start_monotonic': aggregate_start,
              'aggregate_deadline_monotonic': deadline, 'aggregate_budget_seconds': BUDGET,
              'module_order': ORDER, 'address_space_bytes': MEMORY, 'receipts': []}
    save(Path(str(stem) + '.started.json'), record)
    try:
        remaining(deadline)
        for name in ORDER:
            target = plan['targets'][name]
            for kind, symbols, group in specs(target):
                record['receipts'].append(stage(plan, baseline, target, kind, symbols, group, slot, deadline, aggregate_start))
        remaining(deadline)
        record['status'] = 'ALL_REQUESTED_MISSING_STAGES_PASSED'
    except BaseException as error:
        record.update(status='STOPPED_ON_FIRST_FAILURE_OR_DEADLINE', error=type(error).__name__ + ': ' + str(error))
        raise
    finally:
        record.update(completed_unix=time.time(), aggregate_elapsed_seconds=time.monotonic() - aggregate_start)
        save(Path(str(stem) + '.json'), record)


@contextlib.contextmanager
def controller_lock():
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / 'controller.lock').open('a+') as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise GateError('Another short-gate invocation is active') from error
        yield


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--slot-receipt')
    args = parser.parse_args()
    if args.run and not args.slot_receipt:
        parser.error('--run requires an explicit --slot-receipt')
    if args.slot_receipt and not args.run:
        parser.error('--slot-receipt requires --run')
    if args.slot_receipt:
        need(args.slot_receipt.strip() == args.slot_receipt and
             not any(ord(character) < 32 for character in args.slot_receipt), 'Invalid slot event reference')
    aggregate_start = time.monotonic()
    deadline = aggregate_start + BUDGET
    with controller_lock():
        plan, baseline, _ = prepare()
        print(json.dumps({'status': plan['status'], 'native_processes_launched': 0,
                          'missing_stage_count': sum(item['status'] == 'MISSING' for item in plan['stages']),
                          'manifest': str(OUT / 'prepared.json')}), flush=True)
        if args.run:
            def interrupted(signum, frame):
                raise KeyboardInterrupt('Short runner received signal ' + str(signum))
            signal.signal(signal.SIGTERM, interrupted)
            signal.signal(signal.SIGHUP, interrupted)
            run(plan, baseline, args.slot_receipt, aggregate_start, deadline)


if __name__ == '__main__':
    try:
        main()
    except (GateError, OSError, KeyError, ValueError) as error:
        print(json.dumps({'status': 'BLOCKED_OR_FAILED', 'error': type(error).__name__ + ': ' + str(error)}), file=sys.stderr)
        raise SystemExit(2)
