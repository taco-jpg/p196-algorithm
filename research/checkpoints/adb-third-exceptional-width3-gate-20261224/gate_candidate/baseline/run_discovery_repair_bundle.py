#!/usr/bin/env python3
"""Exactly three frozen targets, one owned child at a time, one 60s bundle deadline.

Source preparation does not claim a native lease. The owner coordinates the lease
and independent review before invoking this controller with a fresh run identifier.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import sys
import time

B = Path('/workspace/scratch/ac321dc2a3e3')
OUTPUT_BASE = Path('/tmp/p196-r2-short-gates')
PLAN = B / 'runtime/native009_discovery_repair/DISCOVERY_REPAIR_PLAN.json'
PLAN_SHA256 = '1db87628be865c252d42c5a96c64c012e26026efcf43d8262f51e42022418a16'
S = Path('/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux')
L = S / 'bin/lean'
C = Path('/workspace/scratch/aaec22e94ece/lean4checker/.lake/build/bin/lean4checker')
MODULES = ['P196.NeutralNineCap.TransparentFourthScc' + x for x in ('CountAlgebra', 'Count', 'Cycle')]
PASS = 'PASS_LOCAL_STRICT_BUILD_OFFICIAL_REPLAY_IMPORTED_AUDIT'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
WALL, RESERVE, MEMORY, FREE = 60.0, 4.0, 2 * 1024**3, 64 * 1024**2
BUNDLE_DEADLINE = None
OWNED_PID = None

class BudgetStop(Exception):
    pass

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def save(path, data):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')
    tmp.replace(path)

def pin(path, digest):
    if sha(path) != digest:
        raise RuntimeError('Identity mismatch: ' + str(path))

def alarm(_signum, _frame):
    if BUNDLE_DEADLINE is not None and time.monotonic() >= BUNDLE_DEADLINE:
        # Hard stop covers preparation/finalization too. Preserve existing
        # partial receipts; never invent an end time for an unreaped child.
        if OWNED_PID is not None:
            try:
                got, _status = os.waitpid(OWNED_PID, os.WNOHANG)
                if not got:
                    if os.getpgid(OWNED_PID) == OWNED_PID and os.getsid(OWNED_PID) == OWNED_PID:
                        os.killpg(OWNED_PID, signal.SIGKILL)
                    else:
                        os.kill(OWNED_PID, signal.SIGKILL)
                    os.waitpid(OWNED_PID, os.WNOHANG)
            except OSError:
                pass
        os._exit(124)
    raise BudgetStop('Shared native launch/run cutoff reached')

def arm(at):
    remaining = at - time.monotonic()
    if remaining <= 0:
        alarm(None, None)
    signal.setitimer(signal.ITIMER_REAL, remaining)

def guard(cutoff):
    if time.monotonic() + 1.0 >= cutoff:
        raise BudgetStop('Insufficient remaining bundle time; no new child')
    filesystem = OUTPUT_BASE if OUTPUT_BASE.exists() else OUTPUT_BASE.parent
    if shutil.disk_usage(filesystem).free < FREE:
        raise RuntimeError('Disk guard: fewer than 64 MiB free; no new child')

def cleanup(pid, deadline):
    """The PID must be this phase's unreaped fork child; never infer another PID."""
    result = {'pid': pid, 'signals_sent': [], 'reaped': False, 'returncode': None, 'ended_unix': None}
    def poll():
        try:
            got, status = os.waitpid(pid, os.WNOHANG)
        except ChildProcessError:
            result['ownership'] = 'NO_WAITABLE_OWNED_CHILD; NO_FURTHER_SIGNAL'
            return True
        if got:
            result.update(reaped=True, returncode=os.waitstatus_to_exitcode(status), ended_unix=time.time())
            return True
        return False
    if poll():
        return result
    for sig, grace in ((signal.SIGTERM, 0.5), (signal.SIGKILL, 3.0)):
        try:
            # The direct child remains unreaped, so its PID cannot be recycled.
            if os.getpgid(pid) == pid and os.getsid(pid) == pid:
                os.killpg(pid, sig)
                target = 'owned_process_group'
            else:
                os.kill(pid, sig)
                target = 'owned_child_only_before_setsid'
            result['signals_sent'].append({'signal': sig.name, 'target': target})
        except ProcessLookupError:
            pass
        until = min(deadline, time.monotonic() + grace)
        while time.monotonic() < until:
            if poll():
                return result
            time.sleep(min(0.02, max(0.0, until - time.monotonic())))
        if poll():
            return result
    return result

def phase(name, argv, directory, env, cpu, started, deadline):
    global OWNED_PID
    cutoff = deadline - RESERVE
    guard(cutoff)
    log = directory / (name + '.log')
    r = {'phase': name, 'argv': argv, 'cwd': env['LEAN_PATH'],
         'status': 'STARTED', 'started_unix': time.time(), 'ended_unix': None,
         'bundle_elapsed_at_start': time.monotonic() - started,
         'remaining_total_at_start': deadline - time.monotonic(),
         'native_cutoff_monotonic': cutoff, 'bundle_deadline_monotonic': deadline,
         'limits': {'address_space_bytes': MEMORY, 'affinity_cpu': cpu, 'cpus': 1}}
    save(directory / (name + '.json'), r)
    fd = os.open(log, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    pid = None
    begin = time.monotonic()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    stop = None
    rc = None
    try:
        guard(cutoff)
        previous_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
        try:
            pid = os.fork()
        except BaseException:
            signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
            raise
        if pid == 0:
            try:
                os.setsid()
                os.dup2(fd, 1)
                os.dup2(fd, 2)
                os.close(fd)
                os.sched_setaffinity(0, {cpu})
                resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
                cpu_seconds = max(1, min(56, math.ceil(cutoff - time.monotonic())))
                resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
                os.chdir(env['LEAN_PATH'])
                signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
                if time.monotonic() >= cutoff:
                    os.write(2, b'Bundle native cutoff reached before exec; no native tool launched.\n')
                    os._exit(124)
                os.execve(argv[0], argv, env)
            except BaseException as error:
                os.write(2, ('Child setup/exec failed: ' + type(error).__name__ + '\n').encode())
                os._exit(127)
        OWNED_PID = pid
        signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
        r['pid'] = pid
        r['spawn_observed_unix'] = time.time()
        arm(cutoff)
        save(directory / (name + '.json'), r)
        while True:
            if time.monotonic() >= cutoff:
                raise BudgetStop('Shared bundle native cutoff reached')
            got, status = os.waitpid(pid, os.WNOHANG)
            if got:
                rc = os.waitstatus_to_exitcode(status)
                r['ended_unix'] = time.time()
                pid = None
                OWNED_PID = None
                break
            time.sleep(min(0.02, max(0.0, cutoff - time.monotonic())))
    except (BudgetStop, KeyboardInterrupt) as error:
        stop = 'BUNDLE_BUDGET_EXHAUSTED' if isinstance(error, BudgetStop) else 'OPERATOR_INTERRUPTION'
    except Exception as error:
        stop = 'CONTROLLER_PHASE_ERROR'
        r['error_type'] = type(error).__name__
        r['error'] = str(error)
    finally:
        arm(deadline)
        old_int = signal.signal(signal.SIGINT, signal.SIG_IGN)
        try:
            if pid is not None:
                outcome = cleanup(pid, deadline)
                r['cleanup'] = outcome
                if outcome['returncode'] is not None:
                    rc = outcome['returncode']
                r['ended_unix'] = outcome['ended_unix']
                if outcome['reaped']:
                    OWNED_PID = None
        finally:
            signal.signal(signal.SIGINT, old_int)
            os.close(fd)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if time.monotonic() > deadline:
        stop = stop or 'BUNDLE_BUDGET_EXHAUSTED'
    r.update(status=stop or ('PASS' if rc == 0 else 'FAILED'), returncode=rc,
        elapsed_seconds=time.monotonic() - begin, log_sha256=sha(log),
        user_cpu_seconds=after.ru_utime - usage.ru_utime,
        system_cpu_seconds=after.ru_stime - usage.ru_stime,
        peak_child_rss_upper_bound_kib=after.ru_maxrss,
        bundle_elapsed_at_end=time.monotonic() - started,
        termination_confirmed=r['ended_unix'] is not None,
        end_timestamp_kind='observed_child_reap' if r['ended_unix'] is not None else 'UNCONFIRMED',
        recorded_unix=time.time(),
        verification_claim=False if stop else None)
    save(directory / (name + '.json'), r)
    return r

def main():
    global BUNDLE_DEADLINE
    started = time.monotonic()
    started_unix = time.time()
    deadline = started + WALL
    BUNDLE_DEADLINE = deadline
    signal.signal(signal.SIGALRM, alarm)
    arm(deadline)
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    cpu = sorted(os.sched_getaffinity(0))[2 % len(os.sched_getaffinity(0))]
    os.sched_setaffinity(0, {cpu})
    if len(sys.argv) != 2 or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*', sys.argv[1]):
        raise SystemExit('Pass one fresh, safe run identifier after coordinated authorization')
    run_id = sys.argv[1]
    pin(PLAN, PLAN_SHA256)
    plan = read(PLAN)
    pointer = B / 'runtime/native009_discovery_repair/DISCOVERY_REPAIR_OUTPUT_POINTER.json'
    if plan.get('output_base') != str(OUTPUT_BASE) or plan.get('workspace_pointer') != str(pointer):
        raise RuntimeError('Output location differs from the declared plan')
    if pointer.exists():
        raise RuntimeError('Existing output pointer preserved; this plan is single-use')
    if [t['module'] for t in plan['targets']] != MODULES:
        raise RuntimeError('Exactly Algebra, bundled Count, bundled Cycle required')
    if OUTPUT_BASE.is_symlink():
        raise RuntimeError('Output base must not be a symlink')
    root = OUTPUT_BASE / run_id
    if root.exists():
        raise RuntimeError('Existing bundle preserved')
    dirs = [root / 'scc_gate' / m.rsplit('.', 1)[1] / run_id for m in MODULES]
    if any(d.exists() for d in dirs):
        raise RuntimeError('Existing attempts preserved')
    guard(deadline - RESERVE)
    for group in ('tool_pins', 'metadata_pins', 'runtime_core_pins', 'protected_pins'):
        for path, digest in plan[group].items():
            pin(path, digest)
    closure = read(plan['dependency_manifest'])
    if len(closure['modules']) != 63:
        raise RuntimeError('The exact 63-dependency closure is required')
    for item in closure['modules']:
        for kind in ('source', 'object'):
            pin(item[kind]['path'], item[kind]['sha256'])
    for target in plan['targets']:
        pin(target['source_path'], target['source_sha256'])
    for accepted in plan['accepted_prerequisites']:
        pin(accepted['receipt'], accepted['receipt_sha256'])
        r = read(accepted['receipt'])
        if r['status'] != PASS or r['module'] != accepted['module'] or r['source_sha256'] != accepted['source_sha256'] or r['object_sha256'] != accepted['object_sha256']:
            raise RuntimeError('Accepted prerequisite receipt mismatch')
        if len(r['phases']) != 3 or any(p['status'] != 'PASS' or p['returncode'] != 0 for p in r['phases']):
            raise RuntimeError('Prerequisite lacks three successful stages')
    algebra = plan['targets'][0]
    prior_path = Path(algebra['prior_receipt'])
    pin(prior_path, algebra['prior_receipt_sha256'])
    prior = read(prior_path)
    builds = [p for p in prior['phases'] if p['phase'] == 'build']
    if prior['module'] != MODULES[0] or len(builds) != 1 or builds[0]['status'] != 'PASS' or builds[0]['returncode'] != 0:
        raise RuntimeError('Missing exact successful Algebra build')
    if any(p['phase'] in ('replay', 'audit') and p['status'] == 'PASS' for p in prior['phases']):
        raise RuntimeError('Never repeat a completed prior replay/audit')
    if prior['source_sha256'] != algebra['source_sha256'] or prior['object_sha256'] != algebra['object_sha256'] or prior['endpoints'] != algebra['endpoints']:
        raise RuntimeError('Algebra source/object/endpoint receipt mismatch')
    pin(prior_path.parent / 'source.lean', algebra['source_sha256'])
    pin(prior_path.parent / 'build.log', builds[0]['log_sha256'])
    if read(prior_path.parent / 'build.json') != builds[0]:
        raise RuntimeError('Prior build sidecar mismatch')
    expected = 'import ' + MODULES[0] + '\n' + ''.join('#print axioms ' + e + '\n' for e in algebra['endpoints'])
    if (prior_path.parent / 'ImportedAudit.lean').read_text() != expected:
        raise RuntimeError('Prior audit source differs from recorded endpoints')
    guard(deadline - RESERVE)
    envroot = root / 'lean_env'
    envroot.mkdir(parents=True)
    summary = root / 'SHORT_BUNDLE_RECEIPT.json'
    pointer_record = {'status': 'PREPARING_ISOLATED_SHORT_BUNDLE', 'run_id': run_id,
        'output_root': str(root), 'bundle_receipt': str(summary),
        'target_receipts': [str(d / 'receipt.json') for d in dirs],
        'plan_sha256': PLAN_SHA256, 'controller_sha256': sha(__file__),
        'started_unix': started_unix, 'ended_unix': None,
        'guarded_filesystem_path': str(OUTPUT_BASE), 'disk_guard_bytes': FREE,
        'canonical_repository_gate': False, 'P196_decided': False}
    save(pointer, pointer_record)
    for item in closure['modules']:
        for kind, ext in (('source', '.lean'), ('object', '.olean')):
            p = envroot / Path(*item['module'].split('.')).with_suffix(ext)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.symlink_to(item[kind]['path'])
    for path in plan['protected_pins']:
        original = Path(path)
        rel = original.relative_to(B / 'scc_analysis/lean_env')
        p = envroot / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        if original == Path(algebra['source_path']).with_suffix('.olean'):
            with original.open('rb') as source_file, p.open('xb') as target_file:
                shutil.copyfileobj(source_file, target_file)
            if p.is_symlink() or not p.is_file():
                raise RuntimeError('Reused Algebra target must be a regular file')
            pin(p, algebra['object_sha256'])
        else:
            p.symlink_to(original)
    env = dict(os.environ)
    env.update(LEAN_SYSROOT=str(S), LEAN_NUM_THREADS='1', LEAN_PATH=str(envroot), PATH=str(S / 'bin') + ':' + env.get('PATH', ''))
    bundle = {'status': 'STARTED', 'run_id': run_id, 'controller_sha256': sha(__file__),
        'plan_sha256': PLAN_SHA256, 'started_unix': started_unix, 'ended_unix': None,
        'total_wall_seconds': WALL, 'cleanup_reserve_seconds': RESERVE,
        'targets': MODULES, 'canonical_repository_gate': False, 'P196_decided': False}
    save(summary, bundle)
    contexts = []
    for index, target in enumerate(plan['targets']):
        directory = dirs[index]
        directory.mkdir(parents=True)
        source = envroot / Path(*target['module'].split('.')).with_suffix('.lean')
        if index:
            shutil.copyfile(target['source_path'], source)
        shutil.copyfile(target['source_path'], directory / 'source.lean')
        audit = directory / 'ImportedAudit.lean'
        audit.write_text('import ' + target['module'] + '\n' + ''.join('#print axioms ' + e + '\n' for e in target['endpoints']))
        r = {'status': 'PREPARED_UNLAUNCHED', 'module': target['module'],
            'source_sha256': target['source_sha256'], 'endpoints': target['endpoints'],
            'runner_sha256': bundle['controller_sha256'], 'plan_sha256': PLAN_SHA256,
            'bundle_receipt': str(summary), 'object_path': str(source.with_suffix('.olean')),
            'tool_pins': plan['tool_pins'], 'environment': {k: env[k] for k in ('LEAN_SYSROOT', 'LEAN_NUM_THREADS', 'LEAN_PATH')},
            'limits': {'address_space_bytes': MEMORY, 'cpus': 1, 'affinity_cpu': cpu, 'whole_bundle_wall_seconds': WALL},
            'limits_scope': 'New native stages only; reused build retains its original recorded limits.',
            'new_module_source_builds': 0, 'canonical_repository_gate': False, 'phases': []}
        if index == 0:
            for name in ('build.log', 'build.json'):
                shutil.copyfile(prior_path.parent / name, directory / name)
            r.update(object_sha256=algebra['object_sha256'], phases=[builds[0]],
                build_evidence_reuse={'receipt': str(prior_path), 'receipt_sha256': algebra['prior_receipt_sha256'],
                    'build_phase_sha256': sha(prior_path.parent / 'build.json'), 'original_limits': prior['limits'],
                    'new_module_source_builds': 0, 'reused_phases': ['build']})
        save(directory / 'receipt.json', r)
        contexts.append((target, directory, source, audit, r))
    failure = None
    for index, (target, directory, source, audit, r) in enumerate(contexts):
        if failure:
            r.update(status='FAILED_NOT_LAUNCHED_AFTER_BUNDLE_STOP', stop_reason=failure, verification_claim=False)
            save(directory / 'receipt.json', r)
            continue
        obj = source.with_suffix('.olean')
        stages = ([] if index == 0 else [('build', [str(L), '-j1', '-DElab.async=false', '-DwarningAsError=true', '-o', str(obj), str(source)])])
        stages += [('replay', [str(C), target['module']]), ('audit', [str(L), '-j1', '-DElab.async=false', '-DwarningAsError=true', str(audit)])]
        try:
            for name, argv in stages:
                guard(deadline - RESERVE)
                pin(source, r['source_sha256'])
                if name != 'build':
                    pin(obj, r['object_sha256'])
                p = phase(name, argv, directory, env, cpu, started, deadline)
                r['phases'].append(p)
                if name == 'build' and 'pid' in p:
                    r['new_module_source_builds'] += 1
                if obj.is_file():
                    observed_object = sha(obj)
                    r['observed_object_sha256'] = observed_object
                    if name != 'build' and observed_object != r['object_sha256']:
                        raise RuntimeError('Source-bound object changed during ' + name)
                    r['object_sha256'] = observed_object
                    r['object_bytes'] = obj.stat().st_size
                if p['status'] != 'PASS' or p['returncode'] != 0:
                    raise RuntimeError('Stage stopped: ' + name + ':' + p['status'])
                pin(source, r['source_sha256'])
                save(directory / 'receipt.json', r)
            inventories = {}
            text = (directory / 'audit.log').read_text()
            for endpoint in r['endpoints']:
                matches = list(re.finditer(re.escape("'" + endpoint + "'") + r' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])', text))
                if len(matches) != 1:
                    raise RuntimeError('Missing or duplicate endpoint inventory: ' + endpoint)
                values = [] if matches[0].group(2) is None else [x.strip() for x in matches[0].group(2).split(',') if x.strip()]
                if not set(values) <= AXIOMS:
                    raise RuntimeError('Disallowed endpoint axioms: ' + endpoint)
                inventories[endpoint] = values
            pin(source, r['source_sha256'])
            pin(obj, r['object_sha256'])
            if time.monotonic() > deadline:
                raise BudgetStop('Whole-bundle deadline exhausted during result recording')
            r.update(status=PASS, axioms=inventories, verification_claim=True)
        except (Exception, KeyboardInterrupt) as error:
            failure = type(error).__name__ + ': ' + str(error)
            r.update(status='FAILED_BUNDLE_STOP', stop_reason=failure, verification_claim=False,
                object_validity='NO_ACCEPTANCE_FROM_PARTIAL_OUTPUT')
        save(directory / 'receipt.json', r)
    if time.monotonic() > deadline:
        failure = failure or 'Whole-bundle deadline exceeded during finalization'
    bundle.update(status='FAILED_FIRST_STOP' if failure else 'PASS_ALL_THREE_LOCAL_TARGETS',
        stop_reason=failure, elapsed_seconds=time.monotonic() - started, ended_unix=time.time(),
        target_receipts=[str(d / 'receipt.json') for d in dirs],
        new_module_source_builds=sum(ctx[4]['new_module_source_builds'] for ctx in contexts))
    save(summary, bundle)
    pointer_record.update(status=bundle['status'], ended_unix=bundle['ended_unix'],
        bundle_receipt_sha256=sha(summary))
    save(pointer, pointer_record)
    print(json.dumps(bundle), flush=True)
    return 1 if failure else 0

if __name__ == '__main__':
    raise SystemExit(main())
