"""Frozen-plan gate: one 60s deadline, sequential children, 2GiB per child.

Default mode performs preflight only. No dependency is compiled or replayed.
Missing RunCompletion compile/replay/audit acceptance pins block all launches.
"""
import argparse
import datetime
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

START = time.monotonic()
BUDGET = 60.0
DEADLINE = START + BUDGET
MEMORY = 2 * 1024 ** 3
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
NATIVE_PROCESSES_STARTED = 0


class Blocked(Exception):
    pass


class Exhausted(Exception):
    pass


def remaining():
    value = DEADLINE - time.monotonic()
    if value <= 0:
        raise Exhausted('Aggregate 60-second deadline reached.')
    return value


def sha(path):
    path = Path(path)
    if not path.is_file():
        return None
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def require(condition, message):
    if not condition:
        raise Blocked(message)


def verify_pin(pin):
    require(isinstance(pin, dict), 'Missing file pin.')
    expected = pin.get('sha256')
    require(isinstance(expected, str) and re.fullmatch(r'[0-9a-f]{64}', expected),
            'Unresolved SHA256 pin: ' + str(pin.get('path')))
    path = Path(pin['path'])
    require(sha(path) == expected, 'File identity mismatch: ' + str(path))
    require(path.stat().st_size == pin['bytes'], 'File size mismatch: ' + str(path))
    return path


def save_bytes(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(data)
    path.chmod(0o444)


def save_json(path, data):
    save_bytes(path, (json.dumps(data, indent=2, ensure_ascii=False) + '\n').encode())


def snapshot(source, destination):
    save_bytes(destination, Path(source).read_bytes())
    return {'path': str(destination), 'sha256': sha(destination),
            'bytes': destination.stat().st_size}


def axiom_rows(log_path, endpoints):
    text = Path(log_path).read_text()
    rows = []
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        axioms = {x.strip() for x in match.group(2).split(',') if x.strip()}
        require(axioms <= ALLOWED_AXIOMS,
                'Unapproved axiom in ' + match.group(1) + ': ' + repr(sorted(axioms)))
        rows.append(match.group(1))
    rows += re.findall(r"'([^']+)' does not depend on any axioms", text)
    require(len(rows) == len(set(rows)) == len(endpoints), 'Missing or duplicate axiom audit rows.')
    require(set(rows) == set(endpoints), 'Axiom audit endpoint set differs from frozen plan.')
    require('sorryAx' not in text, 'sorryAx appeared in verification log.')
    return len(rows)


def bindings(imports, actual):
    result = {}
    for module, pins in imports['approved_dependency_bindings'].items():
        result[module] = {ext: sha(pins[ext]['path']) if actual else pins[ext]['sha256']
                          for ext in ['lean', 'olean']}
    rc = imports['run_completion']
    result['P196/Direct196History100/RunCompletion'] = {
        'lean': sha(rc['source']['path']) if actual else rc['source']['sha256'],
        'olean': sha(rc['object']['path']) if actual else rc['object']['sha256']}
    return result


def reject_recorded_failure(record, context, require_status=False):
    """Legacy receipts need a separately pinned explicit acceptance summary."""
    if require_status or 'status' in record:
        require(record.get('status') == 'passed', context + ' is not explicitly passed.')
    if require_status or 'errors' in record:
        require(record.get('errors') == [], context + ' has missing or nonempty errors.')
    require(record.get('error') is None, context + ' records an error.')
    if 'success' in record:
        require(record['success'] is True, context + ' records unsuccessful completion.')
    for elapsed_key, budget_key in [
            ('aggregate_elapsed_after', 'aggregate_budget_seconds'),
            ('aggregate_elapsed', 'aggregate_budget_seconds'),
            ('aggregate_elapsed', 'budget_seconds'), ('seconds', 'timeout_seconds')]:
        if elapsed_key in record and budget_key in record:
            elapsed, budget = record[elapsed_key], record[budget_key]
            require(type(elapsed) in [int, float] and type(budget) in [int, float]
                    and math.isfinite(elapsed) and math.isfinite(budget)
                    and 0 <= elapsed <= budget and budget > 0,
                    context + ' records an invalid or exceeded execution budget.')


def verify_run_completion_acceptance(imports, dependency_root):
    rc = imports['run_completion']
    require(rc.get('module') == 'P196.Direct196History100.RunCompletion',
            'Wrong prerequisite module.')
    verify_pin(rc['source'])
    verify_pin(rc['audit_source'])
    require(rc['object'].get('sha256') is not None,
            'BLOCKED: RunCompletion future object pin is explicitly unresolved.')
    verify_pin(rc['object'])
    summary_path = verify_pin(rc.get('acceptance_summary'))
    summary = json.loads(summary_path.read_text())
    reject_recorded_failure(summary, 'RunCompletion overall acceptance', require_status=True)
    require(summary.get('schema') == 1 and summary.get('module') == rc['module'],
            'RunCompletion overall acceptance schema/module mismatch.')
    require(summary.get('source_sha256') == rc['source']['sha256']
            and summary.get('object_sha256') == rc['object']['sha256']
            and summary.get('audit_source_sha256') == rc['audit_source']['sha256'],
            'RunCompletion overall acceptance source/object/audit mismatch.')
    require(isinstance(summary.get('stages'), dict)
            and set(summary['stages']) == {'compile', 'replay', 'audit'},
            'RunCompletion overall acceptance must include exactly three stages.')
    legacy = {m: {e: p[e]['sha256'] for e in ['lean', 'olean']}
              for m, p in imports['approved_dependency_bindings'].items()}
    for stage in ['compile', 'replay', 'audit']:
        pin = rc.get('acceptance', {}).get(stage)
        require(isinstance(pin, dict), 'BLOCKED: RunCompletion ' + stage + ' acceptance pin is unresolved.')
        receipt_path, log_path = verify_pin(pin['receipt']), verify_pin(pin['log'])
        accepted = summary['stages'][stage]
        require(isinstance(accepted, dict), 'Malformed RunCompletion accepted stage.')
        reject_recorded_failure(accepted, 'RunCompletion accepted ' + stage, require_status=True)
        require(accepted.get('receipt_sha256') == pin['receipt']['sha256']
                and accepted.get('log_sha256') == pin['log']['sha256'],
                'RunCompletion overall acceptance does not bind the exact receipt/log.')
        rec = json.loads(receipt_path.read_text())
        reject_recorded_failure(rec, 'RunCompletion raw ' + stage + ' receipt')
        require(rec.get('stage') == stage and type(rec.get('exit_code')) is int
                and rec['exit_code'] == 0,
                'RunCompletion receipt is not a successful ' + stage + ' execution.')
        require(rec.get('cwd') == dependency_root
                and rec.get('LEAN_PATH') == dependency_root + ':' + imports['toolchain']['library_root'],
                'RunCompletion receipt used a different dependency search path.')
        require(rec.get('source_sha256_before') == rc['source']['sha256'] == rec.get('source_sha256_after'),
                'RunCompletion receipt source identity mismatch.')
        require(rec.get('object_sha256_after') == rc['object']['sha256'],
                'RunCompletion receipt object identity mismatch.')
        if stage != 'compile':
            require(rec.get('object_sha256_before') == rc['object']['sha256'],
                    'RunCompletion replay/audit did not preserve the pinned object.')
        require(rec.get('audit_source_sha256') == rc['audit_source']['sha256'],
                'RunCompletion audit source mismatch.')
        require(rec.get('log_sha256') == pin['log']['sha256'], 'RunCompletion receipt/log mismatch.')
        require(rec.get('dependencies_before') == legacy == rec.get('dependencies_after'),
                'RunCompletion accepted dependencies differ from frozen inputs.')
        require(rec.get('command') == pin.get('command'), 'RunCompletion command is not explicitly pinned.')
        command = rec['command']
        require(isinstance(command, list) and len(command) >= 2, 'Malformed RunCompletion command.')
        if stage == 'replay':
            require(command == [imports['toolchain']['checker']['path'], '-v', rc['module']],
                    'RunCompletion replay is not the pinned official checker/module.')
        else:
            expected = [imports['toolchain']['lean']['path'], '-j1', '-DwarningAsError=true',
                        '-DautoImplicit=false', '-DElab.async=false']
            target = rc['source']['path'] if stage == 'compile' else rc['audit_source']['path']
            if stage == 'compile':
                expected += ['-o', rc['object']['path']]
            expected += [target]
            require(command == expected, 'RunCompletion exact command/source/object target mismatch.')
            axiom_rows(log_path, rc['endpoints'])
        remaining()


def preflight(plan):
    require(plan.get('schema') == 1, 'Unknown gate plan schema.')
    require(plan.get('module') == 'P196.Direct196History100.PatternBundle', 'Wrong bundle module.')
    require(Path(verify_pin(plan['harness'])).resolve() == Path(__file__).resolve(),
            'The executing harness is not the pinned harness.')
    require(plan['aggregate_budget_seconds'] == BUDGET, 'Plan must specify exactly60 seconds.')
    require(plan['address_space_limit_bytes'] == MEMORY, 'Plan must specify exactly2GiB.')
    require(plan['max_concurrent_native_children'] == 1, 'Plan process limit must be1.')
    for pin in plan['frozen_files']:
        verify_pin(pin)
        remaining()
    sources = json.loads(verify_pin(plan['source_manifest']).read_text())
    for pin in sources['files']:
        verify_pin(pin)
        remaining()
    components = json.loads(verify_pin(plan['component_manifest']).read_text())
    imports = json.loads(verify_pin(plan['import_manifest']).read_text())
    audit_manifest = json.loads(verify_pin(plan['audit_manifest']).read_text())
    require(components.get('schema') == imports.get('schema') == 1,
            'Unknown component/import manifest schema.')
    require(components.get('module') == plan['module'] and components.get('component_count') == 3,
            'Component manifest module/count mismatch.')
    require(components['endpoints'] == plan['endpoints'] and len(plan['endpoints']) == 22,
            'Bundle endpoint list differs from the fixed22 endpoints.')
    require(components['source'] == plan['source'] and components['audit_source'] == plan['audit_source'],
            'Plan source/audit pins differ from the exact component manifest.')
    source = verify_pin(plan['source'])
    audit = verify_pin(plan['audit_source'])
    require(audit_manifest.get('schema') == 1 and audit_manifest.get('module') == plan['module']
            and audit_manifest.get('audit_source') == plan['audit_source']
            and audit_manifest.get('endpoints') == plan['endpoints']
            and set(audit_manifest.get('permitted_axioms', [])) == ALLOWED_AXIOMS,
            'Audit manifest differs from the frozen module/endpoints/axiom policy.')
    audit_text = audit.read_text()
    require(re.findall(r'^#check (\S+)\s*$', audit_text, re.M) == plan['endpoints']
            and re.findall(r'^#print axioms (\S+)\s*$', audit_text, re.M) == plan['endpoints'],
            'Imported audit source does not check every frozen endpoint exactly once.')
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', source.read_text()),
            'Forbidden declaration or proof placeholder token in bundle source.')
    for pins in imports['approved_dependency_bindings'].values():
        verify_pin(pins['lean'])
        verify_pin(pins['olean'])
        remaining()
    for key in ['lean', 'checker', 'Std_source', 'Std_object']:
        verify_pin(imports['toolchain'][key])
    verify_run_completion_acceptance(imports, plan['dependency_lean_root'])
    require(bindings(imports, True) == bindings(imports, False), 'Dependency identity mismatch.')
    remaining()
    return imports


def stop_child(child):
    if child is not None and child.poll() is None:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            child.wait(timeout=1.0)
        except subprocess.TimeoutExpired:
            return False
    return True


def run_stage(stage, plan, imports, attempt, overlay, source, obj, audit, compiled_hash):
    global NATIVE_PROCESSES_STARTED
    remaining()
    stage_dir = attempt / stage
    stage_dir.mkdir(exist_ok=False)
    snapshots = {
        'source': snapshot(source, stage_dir / 'source.lean.txt'),
        'audit': snapshot(audit, stage_dir / 'audit.lean.txt'),
        'imports': snapshot(plan['import_manifest']['path'], stage_dir / 'imports.json'),
    }
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join([str(overlay), plan['dependency_lean_root'], imports['toolchain']['library_root']])
    env['LEAN_NUM_THREADS'] = '1'
    flags = ['-j1', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
    if stage == 'compile':
        require(not obj.exists(), 'Refusing to overwrite a pre-existing bundle object.')
        command = [imports['toolchain']['lean']['path']] + flags + ['-o', str(obj), str(source)]
    elif stage == 'replay':
        command = [imports['toolchain']['checker']['path'], '-v', plan['module']]
    else:
        command = [imports['toolchain']['lean']['path']] + flags + [str(audit)]
    before = bindings(imports, True)
    require(before == bindings(imports, False), 'Dependency identity drift before ' + stage)
    require(sha(source) == plan['source']['sha256'], 'Bundle source drift before ' + stage)
    require(sha(audit) == plan['audit_source']['sha256'], 'Audit source drift before ' + stage)
    if stage != 'compile':
        require(sha(obj) == compiled_hash, 'Bundle object drift before ' + stage)
    for key in ['lean', 'checker']:
        verify_pin(imports['toolchain'][key])
    timeout = remaining()
    cpu_limit = max(1, math.ceil(timeout))
    rec = {
        'plan_sha256': sha(attempt / 'plan.json'), 'harness_sha256': plan['harness']['sha256'],
        'stage': stage, 'module': plan['module'], 'command': command, 'cwd': str(overlay),
        'LEAN_PATH': env['LEAN_PATH'], 'LEAN_NUM_THREADS': '1',
        'source_sha256_before': sha(source), 'object_sha256_before': sha(obj),
        'audit_source_sha256': sha(audit), 'dependencies_before': before,
        'address_space_limit_bytes': MEMORY, 'cpu_limit_seconds': cpu_limit,
        'aggregate_budget_seconds': BUDGET, 'aggregate_elapsed_before': time.monotonic() - START,
        'timeout_seconds_at_command_freeze': timeout, 'deadline_monotonic': DEADLINE,
        'snapshots': snapshots, 'started_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    save_json(stage_dir / 'command.json', rec)
    rec['command_manifest_sha256'] = sha(stage_dir / 'command.json')
    log = stage_dir / 'output.log'
    child, errors = None, []
    stage_start = time.monotonic()

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    try:
        remaining()
        with log.open('xb') as stream:
            child = subprocess.Popen(command, cwd=overlay, env=env, stdout=stream,
                                     stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
            NATIVE_PROCESSES_STARTED += 1
            rec['pid'] = child.pid
            rec['wait_timeout_seconds'] = remaining()
            rec['exit_code'] = child.wait(timeout=rec['wait_timeout_seconds'])
        if rec['exit_code'] != 0:
            errors.append('Native process returned a nonzero exit code.')
    except (subprocess.TimeoutExpired, Exhausted) as error:
        rec['exit_code'] = 'aggregate_timeout'
        errors.append(str(error))
    except BaseException as error:
        rec['exit_code'] = 'launch_or_interrupt_error'
        errors.append(type(error).__name__ + ': ' + str(error))
    finally:
        rec['child_reaped'] = stop_child(child)
        if not rec['child_reaped']:
            errors.append('SIGKILL requested, but child cleanup did not finish within1 second.')
        if not log.exists():
            save_bytes(log, b'')
        log.chmod(0o444)

    rec.update(seconds=time.monotonic() - stage_start,
               source_sha256_after=sha(source), object_sha256_after=sha(obj),
               log_sha256=sha(log), dependencies_after=bindings(imports, True),
               peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if rec['source_sha256_after'] != plan['source']['sha256'] or sha(audit) != plan['audit_source']['sha256']:
        errors.append('Frozen source/audit bytes changed during the stage.')
    if rec['dependencies_after'] != before:
        errors.append('Dependency source/object bytes changed during the stage.')
    for key in ['lean', 'checker']:
        if sha(imports['toolchain'][key]['path']) != imports['toolchain'][key]['sha256']:
            errors.append('Pinned executable changed during the stage: ' + key)
    if rec['object_sha256_after'] is None:
        errors.append('No bundle object exists after the stage.')
    if stage != 'compile' and rec['object_sha256_after'] != compiled_hash:
        errors.append('Compiled bundle object changed during replay/audit.')
    if not errors and stage in ['compile', 'audit']:
        try:
            rec['axiom_endpoints_checked'] = axiom_rows(log, plan['endpoints'])
        except Blocked as error:
            errors.append(str(error))
    rec['aggregate_elapsed_after'] = time.monotonic() - START
    if rec['aggregate_elapsed_after'] > BUDGET:
        errors.append('Aggregate budget exhausted; no subsequent stage is permitted.')
    rec['finished_at_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    rec['errors'] = errors
    rec['status'] = 'passed' if not errors and rec.get('exit_code') == 0 else 'failed'
    save_json(stage_dir / 'receipt.json', rec)
    if obj.exists():
        obj.chmod(0o444)
    print(json.dumps({'stage': stage, 'status': rec['status'], 'exit_code': rec['exit_code'],
                      'aggregate_elapsed': rec['aggregate_elapsed_after'],
                      'receipt_sha256': sha(stage_dir / 'receipt.json')}, ensure_ascii=False), flush=True)
    return rec


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--expected-plan-sha256', required=True)
    parser.add_argument('--attempt', required=True)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    require(re.fullmatch(r'[A-Za-z0-9_-]{1,48}', args.attempt), 'Invalid immutable attempt identifier.')
    require(sha(args.plan) == args.expected_plan_sha256, 'Plan differs from its explicitly supplied frozen hash.')
    plan = json.loads(args.plan.read_text())
    attempt = Path(plan['attempt_root']) / args.attempt
    attempt.mkdir(parents=True, exist_ok=False)
    snapshot(args.plan, attempt / 'plan.json')
    pre = {'plan_sha256': sha(args.plan), 'execute_requested': args.execute,
           'native_processes_started': 0, 'aggregate_budget_seconds': BUDGET}
    try:
        imports = preflight(plan)
        pre['status'] = 'ready'
    except (Blocked, Exhausted, KeyError, OSError, ValueError) as error:
        pre.update(status='blocked', reason=str(error), aggregate_elapsed=time.monotonic() - START)
        save_json(attempt / 'preflight.json', pre)
        print(json.dumps(pre, indent=2, ensure_ascii=False), flush=True)
        return 2
    pre['aggregate_elapsed'] = time.monotonic() - START
    save_json(attempt / 'preflight.json', pre)
    if not args.execute:
        print(json.dumps(pre, indent=2, ensure_ascii=False), flush=True)
        return 0

    with (Path(plan['attempt_root']) / '.native.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise Blocked('Another pattern-bundle native gate holds the local lock.') from error
        remaining()
        overlay = attempt / 'lean'
        source = overlay / 'P196/Direct196History100/PatternBundle.lean'
        obj = source.with_suffix('.olean')
        audit = overlay / 'PatternBundleAudit.lean'
        snapshot(plan['source']['path'], source)
        snapshot(plan['audit_source']['path'], audit)
        results, compiled_hash, current_stage = [], None, None
        summary = {'plan_sha256': sha(args.plan), 'source_sha256': plan['source']['sha256'],
                   'module': plan['module'], 'budget_seconds': BUDGET, 'stages': [],
                   'errors': [], 'status': 'incomplete'}
        try:
            for stage in ['compile', 'replay', 'audit']:
                current_stage = stage
                remaining()
                result = run_stage(stage, plan, imports, attempt, overlay, source, obj, audit, compiled_hash)
                results.append(result)
                summary['stages'].append({'stage': stage, 'status': result['status'],
                                          'receipt_sha256': sha(attempt / stage / 'receipt.json'),
                                          'log_sha256': result['log_sha256']})
                if result['status'] != 'passed':
                    summary['status'] = 'failed'
                    summary['errors'].extend(result['errors'])
                    break
                if stage == 'compile':
                    compiled_hash = result['object_sha256_after']
            if len(results) == 3 and all(x['status'] == 'passed' for x in results):
                remaining()
                summary['status'] = 'passed'
        except (Blocked, Exhausted, OSError, ValueError) as error:
            summary.update(status='failed', reason=str(error), failed_preparation_stage=current_stage)
            summary['errors'].append(str(error))
        summary['aggregate_elapsed'] = time.monotonic() - START
        if summary['aggregate_elapsed'] > BUDGET:
            summary.update(status='failed', reason='Aggregate deadline exhausted.')
            summary['errors'].append('Aggregate deadline exhausted.')
        summary['object_sha256'] = sha(obj)
        summary['native_processes_started'] = NATIVE_PROCESSES_STARTED
        summary['receipt_finalization_may_follow_native_deadline'] = True
        save_json(attempt / 'summary.json', summary)
        print(json.dumps(summary, indent=2, ensure_ascii=False), flush=True)
        return 0 if summary['status'] == 'passed' else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (Blocked, Exhausted, FileExistsError, OSError, KeyError, ValueError) as error:
        print(json.dumps({'status': 'blocked_or_failed', 'reason': str(error),
                          'aggregate_elapsed': time.monotonic() - START}, ensure_ascii=False), flush=True)
        sys.exit(2)
