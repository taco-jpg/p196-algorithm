#!/usr/bin/env python3
"""Pinned three-module gate; prepare by default, execute only with --run.

Execution requires an actual coordinated native-slot receipt supplied by
the caller. One child process runs at a time, with 2GiB address space and
an enforced 60-second aggregate native wall budget. Every real outcome
is retained; a failure or timeout stops the bundle immediately.
"""
import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
INTAKE = Path('/workspace/scratch/07e75ec900ea/triple_product/intake.json')
INTAKE_SHA = '5871ac373c847abc5ea5d022ee6da23fb73954a42ff316661c470dc8cfc89a5e'
LEAN = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean')
CHECKER = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
TARGETS = [
    ('TripleProduct', '4c58249213de9de1cca815ef3ed2b160a01b13a60087295feb7356062b85d13b'),
    ('TripleProductConstraints', '095e2525f7611c2c2dff514bc3989bf0bade7b93b9d1825fc259eee665722846'),
    ('TripleProductProfiles', 'c626c6f58b65b5d41cec0f187c1fdcf2e29c44001cb0932ec72369c3e4237a92'),
]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def dependencies(intake):
    result = {}
    for module, item in intake['modules'].items():
        source_hash = digest(item['frozen_source_path'])
        object_hash = digest(item['overlay_object_path'])
        assert source_hash == item['source_sha256'], (module, 'source changed')
        assert object_hash == item['object_sha256'], (module, 'object changed')
        result[module] = {'source_sha256': source_hash, 'object_sha256': object_hash}
    return result


def endpoints(source):
    text = source.read_text()
    namespace = re.search(r'^namespace (\S+)\s*$', text, re.M).group(1)
    names = re.findall(r'^#print axioms (\S+)\s*$', text, re.M)
    return [namespace + '.' + name for name in names]


def audit_axioms(log, names):
    observed = {}
    for name in names:
        prefix = "'" + re.escape(name) + "'"
        match = re.search(prefix + r' depends on axioms:\s*\[([^\]]*)\]', log, re.S)
        if match:
            axioms = [a.strip() for a in match.group(1).split(',') if a.strip()]
        elif re.search(prefix + r' does not depend on any axioms', log):
            axioms = []
        else:
            raise RuntimeError('Missing imported axiom output: ' + name)
        if set(axioms) - ALLOWED_AXIOMS:
            raise RuntimeError('Forbidden imported axioms: ' + name)
        observed[name] = axioms
    return observed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--slot')
    parser.add_argument('--attempt', type=int, default=1)
    args = parser.parse_args()
    assert digest(INTAKE) == INTAKE_SHA
    intake = json.loads(INTAKE.read_text())
    assert intake['dependency_closure_complete']
    assert intake['missing_acceptance_or_source_bindings'] == []
    assert digest(LEAN) == LEAN_SHA and digest(CHECKER) == CHECKER_SHA
    before_dependencies = dependencies(intake)
    overlay = Path(intake['overlay_directory'])
    frozen = []
    for short, pin in TARGETS:
        module = 'P196.Direct196Nongrowth.' + short
        source = ROOT / (module.replace('.', '/') + '.lean')
        assert digest(source) == pin, (module, 'source pin mismatch')
        frozen.append({'module': module, 'source': str(source),
                       'source_sha256': pin, 'endpoints': endpoints(source)})
    preflight = {'status': 'PREPARED_NO_NATIVE_EXECUTION', 'time_utc': utc(),
                 'intake_sha256': INTAKE_SHA, 'dependencies': before_dependencies,
                 'targets': frozen, 'native_wall_budget_seconds': 60,
                 'address_space_bytes': 2 * 1024**3,
                 'compiler_sha256': LEAN_SHA, 'checker_sha256': CHECKER_SHA,
                 'controller_sha256': digest(__file__)}
    if not args.run:
        print(json.dumps(preflight, indent=2))
        return
    if not args.slot:
        raise SystemExit('--run requires the actual coordinated --slot receipt')
    attempt = ROOT / 'triple_product' / 'gates' / f'attempt{args.attempt:03d}'
    attempt.mkdir(parents=True, exist_ok=False)
    preflight['slot'] = args.slot
    (attempt / 'preflight.json').write_text(json.dumps(preflight, indent=2) + '\n')
    env = os.environ.copy()
    env['PATH'] = str(LEAN.parent) + ':' + env['PATH']
    env['LEAN_PATH'] = str(overlay)
    env['LEAN_NUM_THREADS'] = '1'
    used = 0.0
    receipts = []
    failed = False
    accepted_new = {}
    for target in frozen:
        module, source = target['module'], Path(target['source'])
        short = module.rsplit('.', 1)[1]
        obj = overlay / (module.replace('.', '/') + '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        (attempt / (short + '.lean.txt')).write_bytes(source.read_bytes())
        audit = attempt / (short + 'ImportedAudit.lean')
        audit_text = 'import ' + module + '\n' + '\n'.join(
            '#check ' + n + '\n#print axioms ' + n for n in target['endpoints']) + '\n'
        audit.write_text(audit_text)
        audit.with_name(audit.name + '.txt').write_text(audit_text)
        flags = ['-j1', '-DwarningAsError=true', '-DElab.async=false', '-DautoImplicit=false']
        commands = [
            ('compile', [str(LEAN), *flags, '--root=' + str(ROOT), '-o', str(obj), str(source)]),
            ('replay', [str(CHECKER), '-v', module]),
            ('audit', [str(LEAN), *flags, str(audit)]),
        ]
        compiled_object = None
        for stage, command in commands:
            remaining = 60.0 - used
            if remaining <= 0:
                failed = True
                break
            start_utc = utc()
            before_object = digest(obj) if obj.exists() else None
            dependency_error = None
            try:
                dependencies(intake)
                for prior_module, prior in accepted_new.items():
                    assert digest(prior['source']) == prior['source_sha256'], prior_module
                    assert digest(prior['object']) == prior['object_sha256'], prior_module
                assert digest(source) == target['source_sha256'], 'target source changed'
                if stage != 'compile':
                    assert compiled_object is not None and before_object == compiled_object, 'compiled object changed between stages'
            except (AssertionError, OSError) as error:
                dependency_error = repr(error)
            if dependency_error:
                name = short + '-' + stage + '-precondition.json'
                (attempt / name).write_text(json.dumps({'module': module, 'stage': stage,
                    'status': 'NOT_LAUNCHED', 'error': dependency_error,
                    'compiled_object_sha256': compiled_object,
                    'observed_object_sha256': before_object, 'time_utc': utc()}, indent=2) + '\n')
                receipts.append(name)
                failed = True
                break
            log = attempt / (short + '-' + stage + '.log')
            def limits():
                resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
                ceiling = max(1, math.ceil(remaining))
                resource.setrlimit(resource.RLIMIT_CPU, (ceiling, ceiling + 1))
            timed_out = False
            launch_error = None
            exit_code = None
            proc = None
            started = time.monotonic()
            deadline = started + remaining
            with log.open('wb') as handle:
                try:
                    proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=handle,
                        stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
                except (OSError, subprocess.SubprocessError) as error:
                    launch_error = repr(error)
                    handle.write(('LAUNCH_ERROR: ' + launch_error + '\n').encode())
                if proc is not None:
                    try:
                        wait_remaining = deadline - time.monotonic()
                        if wait_remaining <= 0:
                            raise subprocess.TimeoutExpired(command, remaining)
                        exit_code = proc.wait(timeout=wait_remaining)
                    except subprocess.TimeoutExpired:
                        timed_out = True
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        exit_code = proc.wait()
            elapsed = time.monotonic() - started
            used += elapsed
            receipt = {'module': module, 'stage': stage, 'slot': args.slot,
                'start_utc': start_utc, 'end_utc': utc(), 'command': command,
                'cwd': str(ROOT), 'env': {'LEAN_PATH': str(overlay), 'LEAN_NUM_THREADS': '1',
                    'PATH_prefix': str(LEAN.parent)},
                'exit_code': exit_code, 'timed_out': timed_out, 'seconds': elapsed,
                'launched': proc is not None, 'launch_error': launch_error,
                'aggregate_native_seconds': used, 'budget_remaining_before_seconds': remaining,
                'deadline_exceeded': elapsed > remaining,
                'source_sha256': target['source_sha256'], 'source_after_sha256': digest(source),
                'object_before_sha256': before_object,
                'object_sha256': digest(obj) if obj.exists() else None,
                'log': str(log.relative_to(ROOT)), 'log_sha256': digest(log),
                'max_child_rss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
            if stage == 'compile' and exit_code == 0:
                compiled_object = receipt['object_sha256']
            receipt['compiled_object_sha256'] = compiled_object
            try:
                dependencies(intake)
                for prior_module, prior in accepted_new.items():
                    assert digest(prior['source']) == prior['source_sha256'], prior_module
                    assert digest(prior['object']) == prior['object_sha256'], prior_module
            except (AssertionError, OSError) as error:
                receipt['dependency_error'] = repr(error)
            if exit_code == 0 and stage == 'audit':
                try:
                    receipt['imported_axioms'] = audit_axioms(log.read_text(), target['endpoints'])
                except RuntimeError as error:
                    receipt['audit_error'] = str(error)
            if exit_code == 0 and stage != 'compile':
                receipt['same_object_verified'] = (compiled_object is not None
                    and before_object == compiled_object == receipt['object_sha256'])
            name = short + '-' + stage + '.json'
            (attempt / name).write_text(json.dumps(receipt, indent=2) + '\n')
            receipts.append(name)
            print(json.dumps({'module': module, 'stage': stage, 'exit': exit_code,
                              'seconds': elapsed, 'aggregate_seconds': used}), flush=True)
            failed = (exit_code != 0 or timed_out or receipt['deadline_exceeded']
                or 'audit_error' in receipt or 'dependency_error' in receipt
                or receipt['object_sha256'] is None
                or receipt['source_after_sha256'] != target['source_sha256']
                or receipt.get('same_object_verified') is False)
            if failed:
                break
        if failed:
            break
        accepted_new[module] = {'source': str(source), 'source_sha256': target['source_sha256'],
                                'object': str(obj), 'object_sha256': compiled_object}
    try:
        after_dependencies = dependencies(intake)
        final_dependency_error = None
    except (AssertionError, OSError) as error:
        after_dependencies = None
        final_dependency_error = repr(error)
        failed = True
    summary = {'status': 'STOPPED_WITH_PENDING_STAGES' if failed else 'ALL_THREE_STAGE_TARGETS_PASS',
        'slot': args.slot, 'native_seconds': used, 'receipt_files': receipts,
        'completed_at_utc': utc(), 'dependency_hashes_unchanged': after_dependencies == before_dependencies,
        'final_dependency_error': final_dependency_error,
        'accepted_new_targets': accepted_new,
        'pending_is_not_failure_or_success': True,
        'source_input_commit': 'bbfb20527e75c29ad918a69bfa3ea29bd05228e7'}
    (attempt / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2))
    raise SystemExit(1 if failed else 0)


if __name__ == '__main__':
    main()
