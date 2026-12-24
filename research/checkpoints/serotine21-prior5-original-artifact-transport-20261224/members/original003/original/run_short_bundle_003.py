"""Execute only the sealed five-target bundle after explicit queue allocation.
No stage runs without --execute, a real allocation ID, and the pinned seal.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
PLAN = ROOT / 'verification/short-bundle-003-manifest.json'
SEAL = ROOT / 'verification/short-bundle-003-seal.json'
EXPECTED = ['P196.Direct196Nongrowth.' + n for n in [
    'FourEntryStrong', 'StrongEntryFrontier', 'IncomingFourPredecessorControl',
    'Original1000Mod11Control', 'Original1000PredecessorControl']]
CAP = 2 * 1024 ** 3
BUDGET = 60.0


def now():
    return datetime.now(timezone.utc).isoformat(timespec='microseconds')


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()


def require_hash(path, expected):
    actual = digest(path)
    if actual != expected:
        raise RuntimeError(f'Hash mismatch for {path}: {actual} != {expected}')
    return actual


def save_new(path, value):
    with Path(path).open('x') as f:
        json.dump(value, f, indent=2)
        f.write('\n')


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


class Bundle:
    def __init__(self, plan, directory, allocation, seal_hash):
        self.plan, self.directory = plan, directory
        self.allocation, self.seal_hash = allocation, seal_hash
        self.runroot = directory / 'root'
        self.runroot.mkdir()
        self.logs = directory / 'logs'
        self.logs.mkdir()
        self.seconds, self.process_count = 0.0, 0
        self.receipts, self.produced = [], {}
        self.targets = {x['module']: x for x in plan['targets']}
        self.deps = {x['module']: x for x in plan['dependencies']}
        self.stdlib = {x['module']: x for x in plan['standard_imports']}
        self.env = os.environ.copy()
        self.env['LEAN_PATH'] = str(self.runroot)
        self.env['PATH'] = str(Path(plan['toolchain']['lean']['path']).parent) + os.pathsep + self.env.get('PATH', '')
        self.env['LC_ALL'] = 'C'
        self.env['LEAN_NUM_THREADS'] = '1'
        self.env['KERNEL_REPLAY_JOBS'] = '1'

    def verify_bindings(self):
        if len(self.targets) != len(self.plan['targets']) or len(self.deps) != len(self.plan['dependencies']):
            raise RuntimeError('Duplicate project module binding')
        if len(self.stdlib) != len(self.plan['standard_imports']):
            raise RuntimeError('Duplicate standard module binding')
        if set(self.targets) & set(self.deps) or (set(self.targets) | set(self.deps)) & set(self.stdlib):
            raise RuntimeError('Conflicting module categories')
        known = set(self.targets) | set(self.deps) | set(self.stdlib)
        positions = {name: i for i, name in enumerate(self.targets)}
        for name, item in {**self.deps, **self.targets}.items():
            for imported in item['imports']:
                if imported not in known:
                    raise RuntimeError('Unbound import: ' + name + ' -> ' + imported)
                if imported in self.targets:
                    if name not in self.targets or positions[imported] >= positions[name]:
                        raise RuntimeError('Target dependency is not available earlier: ' + name + ' -> ' + imported)

    def verify_inputs(self):
        self.verify_bindings()
        for item in self.plan['toolchain'].values():
            require_hash(item['path'], item['sha256'])
        for item in self.plan['standard_imports']:
            require_hash(item['path'], item['sha256'])
        for item in self.plan['dependencies']:
            require_hash(item['source_path'], item['source_sha256'])
            require_hash(item['object_path'], item['object_sha256'])
            require_hash(item['acceptance_record'], item['acceptance_record_sha256'])
        for item in self.plan['targets']:
            require_hash(item['source_path'], item['source_sha256'])
        require_hash(self.plan['audit_source']['path'], self.plan['audit_source']['sha256'])

    def prepare(self):
        self.verify_inputs()
        for item in self.plan['dependencies']:
            obj = self.runroot / item['object_relative_path']
            obj.parent.mkdir(parents=True, exist_ok=True)
            os.link(Path(item['object_path']).resolve(), obj)
            os.link(Path(item['source_path']).resolve(), obj.with_suffix('.lean'))
            require_hash(obj, item['object_sha256'])
            require_hash(obj.with_suffix('.lean'), item['source_sha256'])
        for item in self.plan['targets']:
            source = self.runroot / (item['module'].replace('.', '/') + '.lean')
            source.parent.mkdir(parents=True, exist_ok=True)
            with source.open('xb') as f:
                f.write(Path(item['source_path']).read_bytes())
        with (self.runroot / 'ImportedAudit.lean').open('xb') as f:
            f.write(Path(self.plan['audit_source']['path']).read_bytes())

    def source_state(self):
        return {n: require_hash(self.runroot / (n.replace('.', '/') + '.lean'), x['source_sha256'])
                for n, x in self.targets.items()}

    def object_state(self):
        result = {}
        for name, item in self.targets.items():
            p = self.runroot / item['object_relative_path']
            result[name] = digest(p) if p.exists() else None
        return result

    def direct_dependencies(self, modules):
        result = {}
        for name in modules:
            for imported in self.targets[name]['imports']:
                if imported in self.deps:
                    expected = self.deps[imported]['object_sha256']
                    path = self.runroot / (imported.replace('.', '/') + '.olean')
                elif imported in self.targets:
                    if imported not in self.produced:
                        raise RuntimeError('Required target has not been produced: ' + imported)
                    expected = self.produced[imported]
                    path = self.runroot / (imported.replace('.', '/') + '.olean')
                elif imported in self.stdlib:
                    expected = self.stdlib[imported]['sha256']
                    path = Path(self.stdlib[imported]['path'])
                else:
                    raise RuntimeError('Unbound direct import: ' + imported)
                result[imported] = require_hash(path, expected)
        return result

    def stage(self, name, command, modules, kind):
        remaining = BUDGET - self.seconds
        reserve = self.plan['policy']['termination_reserve_seconds']
        if remaining <= reserve:
            raise RuntimeError('Aggregate native budget exhausted before ' + name)
        timeout = remaining - reserve
        before_source = self.source_state()
        before_deps = self.direct_dependencies(modules)
        before_obj = self.object_state()
        if kind == 'compile' and before_obj[modules[0]] is not None:
            raise RuntimeError('Refusing to overwrite target object: ' + modules[0])
        for module, expected in self.produced.items():
            if before_obj[module] != expected:
                raise RuntimeError('Previously produced object changed: ' + module)
        log = self.logs / (name + '.log')
        started_at = now()
        print(json.dumps({'stage': name, 'event': 'starting', 'utc': started_at,
                          'remaining_native_seconds': remaining}), flush=True)
        start = time.monotonic()
        proc, rc, launch_error = None, None, None
        timed_out, unreaped = False, False
        with log.open('xb') as out:
            try:
                proc = subprocess.Popen(command, cwd=self.runroot, env=self.env,
                    stdout=out, stderr=subprocess.STDOUT,
                    preexec_fn=limits, start_new_session=True)
                self.process_count += 1
                try:
                    rc = proc.wait(timeout=max(0.0, timeout - (time.monotonic() - start)))
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    try:
                        rc = proc.wait(timeout=reserve)
                    except subprocess.TimeoutExpired:
                        unreaped = True
            except BaseException as exc:
                launch_error = repr(exc)
                if proc is not None and proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                    try:
                        rc = proc.wait(timeout=reserve)
                    except subprocess.TimeoutExpired:
                        unreaped = True
        elapsed = time.monotonic() - start
        self.seconds += elapsed
        finished_at = now()
        integrity_error = None
        after_source, after_deps, after_obj = None, None, None
        try:
            after_source = self.source_state()
            after_deps = self.direct_dependencies(modules)
            after_obj = self.object_state()
            if after_source != before_source or after_deps != before_deps:
                raise RuntimeError('Source or dependency changed during stage')
            if kind == 'compile' and rc == 0:
                produced = after_obj[modules[0]]
                if produced is None:
                    raise RuntimeError('Compiler exited zero without an object')
                self.produced[modules[0]] = produced
            elif kind != 'compile' and after_obj != before_obj:
                raise RuntimeError('Replay or audit changed a produced object')
        except Exception as exc:
            integrity_error = repr(exc)
        raw = log.read_text(errors='replace')
        warning = re.search(r'(?m)^.*\bwarning:', raw) is not None
        good = (rc == 0 and not timed_out and not unreaped and not launch_error
                and not integrity_error and not warning and self.seconds <= BUDGET)
        receipt = {
            'stage': name, 'kind': kind, 'modules': modules,
            'status': ('PROCESS_PASSED_ENDPOINT_VALIDATION_PENDING' if kind == 'audit' else 'PASSED') if good else 'FAILED_STOPPED',
            'command': command, 'cwd': str(self.runroot),
            'environment': {'LEAN_PATH': str(self.runroot), 'LC_ALL': 'C',
                'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1',
                'PATH_prefix': str(Path(self.plan['toolchain']['lean']['path']).parent)},
            'allocation_reference': self.allocation, 'seal_sha256': self.seal_hash,
            'manifest_sha256': digest(PLAN),
            'started_at_utc': started_at, 'finished_at_utc': finished_at,
            'native_wall_seconds': elapsed, 'aggregate_native_wall_seconds': self.seconds,
            'timeout_seconds': timeout, 'timed_out': timed_out,
            'process_exit_code': rc, 'process_id': proc.pid if proc else None,
            'unreaped_process': unreaped, 'launch_error': launch_error,
            'integrity_error': integrity_error, 'warning_seen': warning,
            'address_space_limit_bytes': CAP,
            'source_hashes_before': before_source, 'source_hashes_after': after_source,
            'object_hashes_before': before_obj, 'object_hashes_after': after_obj,
            'direct_dependency_hashes_before': before_deps,
            'direct_dependency_hashes_after': after_deps,
            'full_dependency_bindings': 'sealed manifest dependencies and standard_imports',
            'raw_log': str(log), 'raw_log_sha256': digest(log),
        }
        path = self.directory / (name + '.json')
        save_new(path, receipt)
        self.receipts.append({'path': str(path), 'sha256': digest(path), 'status': receipt['status']})
        print(json.dumps({'stage': name, 'event': 'finished', 'status': receipt['status'],
                          'aggregate_native_wall_seconds': self.seconds,
                          'receipt': str(path)}), flush=True)
        if not good:
            raise RuntimeError('Stopped at first failed native stage: ' + name)
        return raw

    def execute(self):
        lean = self.plan['toolchain']['lean']['path']
        checker = self.plan['toolchain']['checker']['path']
        flags = ['-j1', '-DautoImplicit=false', '-DElab.async=false', '-DwarningAsError=true']
        for number, item in enumerate(self.plan['targets'], 1):
            module = item['module']
            rel = module.replace('.', '/')
            self.stage(f'{number:02d}-compile', [lean, *flags, '-o', rel + '.olean', rel + '.lean'], [module], 'compile')
            self.stage(f'{number:02d}-replay', [checker, '-v', module], [module], 'replay')
        raw = self.stage('06-full-imported-audit', [lean, *flags, 'ImportedAudit.lean'], EXPECTED, 'audit')
        observed = {}
        errors = []
        for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw, re.DOTALL):
            name = match.group(1)
            if name in observed:
                errors.append('Duplicate audited endpoint: ' + name)
            observed[name] = sorted(x.strip() for x in match.group(2).split(',') if x.strip())
        for match in re.finditer(r"'([^']+)' does not depend on any axioms", raw):
            name = match.group(1)
            if name in observed:
                errors.append('Duplicate audited endpoint: ' + name)
            observed[name] = []
        if set(observed) != set(self.plan['endpoint_inventory']):
            errors.append('Imported audit lacks the exact full endpoint inventory')
        allowed = set(self.plan['policy']['allowed_axioms'])
        if any(not set(values).issubset(allowed) for values in observed.values()):
            errors.append('Disallowed axiom in imported endpoint audit')
        audit_result = self.directory / '06-endpoint-inventory-validation.json'
        save_new(audit_result, {
            'status': 'PASSED' if not errors else 'FAILED_STOPPED',
            'recorded_at_utc': now(), 'requested_endpoints': self.plan['endpoint_inventory'],
            'observed_axioms': observed, 'allowed_axioms': sorted(allowed),
            'errors': errors, 'manifest_sha256': digest(PLAN),
            'raw_log_sha256': digest(self.logs / '06-full-imported-audit.log'),
            'object_hashes': self.object_state(),
        })
        self.receipts.append({'path': str(audit_result), 'sha256': digest(audit_result),
                              'status': 'PASSED' if not errors else 'FAILED_STOPPED'})
        if errors:
            raise RuntimeError('; '.join(errors))
        self.verify_inputs()
        for module, expected in self.produced.items():
            require_hash(self.runroot / (module.replace('.', '/') + '.olean'), expected)
        return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--attempt', required=True)
    parser.add_argument('--allocation', required=True)
    parser.add_argument('--seal-sha256', required=True)
    args = parser.parse_args()
    if not args.execute:
        parser.error('Execution requires --execute and an actual queue allocation')
    if not re.fullmatch(r'[A-Za-z0-9_-]{1,64}', args.attempt):
        parser.error('Invalid attempt identifier')
    if not re.fullmatch(r'[A-Za-z0-9_./:-]{1,128}', args.allocation):
        parser.error('Supply only the actual allocation ID, not private message contents')
    require_hash(SEAL, args.seal_sha256)
    seal = json.loads(SEAL.read_text())
    require_hash(PLAN, seal['manifest_sha256'])
    require_hash(Path(__file__).resolve(), seal['runner_sha256'])
    plan = json.loads(PLAN.read_text())
    assert plan['checkpoint_root'] == str(ROOT)
    assert [x['module'] for x in plan['targets']] == EXPECTED
    assert len(plan['endpoint_inventory']) == 28
    assert len(plan['dependencies']) == 184
    assert plan['project_namespaces'] == ['P196.', 'P196Research13.']
    assert plan['unbound_imports_permitted'] is False
    assert plan['policy']['address_space_limit_bytes'] == CAP
    assert plan['policy']['aggregate_native_wall_seconds'] == BUDGET
    assert plan['policy']['warning_as_error'] is True
    assert plan['native_environment']['LEAN_NUM_THREADS'] == '1'
    assert plan['native_environment']['KERNEL_REPLAY_JOBS'] == '1'
    limits()
    def interrupted(signum, frame):
        raise InterruptedError('Bundle interrupted by signal ' + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    directory = ROOT / 'verification' / ('short-bundle-003-attempt-' + args.attempt)
    directory.mkdir(exist_ok=False)
    started = now()
    save_new(directory / 'bundle-start.json', {
        'status': 'STARTED_AFTER_EXPLICIT_ALLOCATION', 'started_at_utc': started,
        'allocation_reference': args.allocation, 'seal_sha256': args.seal_sha256,
        'manifest_sha256': digest(PLAN), 'runner_sha256': digest(Path(__file__)),
        'target_modules': EXPECTED, 'aggregate_native_wall_limit_seconds': BUDGET,
        'address_space_limit_bytes': CAP,
        'serial_environment': {'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1'},
    })
    bundle = Bundle(plan, directory, args.allocation, args.seal_sha256)
    observed, failure = None, None
    try:
        bundle.prepare()
        observed = bundle.execute()
    except Exception as exc:
        failure = repr(exc)
    result = {
        'status': 'PASSED_ALL_TARGETS' if failure is None else 'FAILED_OR_INCOMPLETE_STOPPED',
        'started_at_utc': started, 'finished_at_utc': now(),
        'allocation_reference': args.allocation,
        'manifest_sha256': digest(PLAN), 'seal_sha256': args.seal_sha256,
        'native_process_count': bundle.process_count,
        'aggregate_native_wall_seconds': bundle.seconds,
        'within_aggregate_native_budget': bundle.seconds <= BUDGET,
        'failure': failure, 'stage_receipts': bundle.receipts,
        'produced_objects': bundle.produced, 'imported_endpoint_axioms': observed,
        'promoted_to_checkpoint_root': False,
        'scope': 'Only these five targets; no historical reconstruction or extra controls executed.',
    }
    output = directory / 'bundle-result.json'
    save_new(output, result)
    print(json.dumps({'status': result['status'], 'result': str(output),
                      'result_sha256': digest(output),
                      'aggregate_native_wall_seconds': bundle.seconds}), flush=True)
    return 0 if failure is None else 1


if __name__ == '__main__':
    sys.exit(main())
