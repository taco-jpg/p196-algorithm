#!/usr/bin/env python3
"""Five-target arena64 repair; invoke only after root obtains a fresh repair lease.

Uses the pinned local runtime and exact accepted dependency bytes.
No Lake, policy edits, replay ledger, runtime download, accepted dependency
compilation, or replay of accepted imported declarations occurs here.
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
LIMITS = {'address_space_bytes': 2147483648, 'cpu_affinity_count': 1,
          'lean_threads': 1, 'stage_cpu_seconds': 1200,
          'stage_wall_seconds': 1200, 'whole_gate_wall_seconds': 3600}
ALLOCATOR_ENV = {'MIMALLOC_ARENA_RESERVE': '64M'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# Exact canonical tools/verify.py expression and line normalization.
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')


class GateFailure(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise GateFailure(message)


def timestamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def atomic_json(path, value):
    with tempfile.NamedTemporaryFile('w', dir=path.parent, prefix='.receipt_',
                                     delete=False, encoding='utf-8') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
        pending = Path(stream.name)
    os.replace(pending, path)


def parse_axioms(text, endpoints):
    text = text.replace('\n ', ' ')
    observed = {}
    for match in AX.finditer(text):
        name = match.group(1)
        require(name not in observed, 'Duplicate axiom output: ' + name)
        observed[name] = [a.strip() for a in (match.group(2) or '').split(',') if a.strip()]
    require(set(observed) == set(endpoints), 'Imported endpoint inventory differs')
    require(all(set(values) <= ALLOWED for values in observed.values()),
            'Imported endpoint uses a disallowed axiom')
    return observed


class Controller:
    def __init__(self, args):
        self.args = args
        self.started = time.monotonic()
        self.deadline = self.started + LIMITS['whole_gate_wall_seconds']
        self.child = None
        self.current = None
        self.plan = None
        self.rules = None
        self.produced = {}
        self.passed = []
        self.owns_work = False
        self.work = Path(args.output).resolve()
        self.root = self.work / 'lean'
        self.receipt_path = self.work / 'receipt.json'
        self.record = {
            'schema': 'p196-positive-target-direct-receipt-v1',
            'status': 'INCOMPLETE_NOT_ACCEPTED', 'started_at_utc': timestamp(),
            'controller_path': str(Path(__file__).resolve()),
            'controller_sha256': sha(__file__),
            'plan_path': str(Path(args.plan).resolve()), 'plan_sha256': args.plan_sha256,
            'queue_ticket_reference': args.ticket,
            'queue_ticket_validation': 'Root responsibility; controller does not acquire a lease',
            'requested_cpu': args.cpu, 'limits': LIMITS,
            'allocator_environment': dict(ALLOCATOR_ENV),
            'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
            'accepted_pair_staging': 'Exact hardlinks, no original permission changes',
            'lake_invocations': 0, 'network_operations': 0,
            'scope': 'Direct strict build, same-object official replay, imported endpoint audit; not canonical repository integration.',
            'targets': [], 'integrity_checks': [], 'P196': 'UNRESOLVED',
        }

    def save(self):
        require(self.owns_work, 'No owned output directory')
        self.record['updated_at_utc'] = timestamp()
        self.record['elapsed_seconds'] = time.monotonic() - self.started
        atomic_json(self.receipt_path, self.record)

    def remaining(self):
        seconds = self.deadline - time.monotonic()
        require(seconds > 0, 'Whole gate wall budget exhausted')
        return seconds

    def pinned(self, path, expected):
        self.remaining()
        path = Path(path)
        require(path.is_file() and not path.is_symlink(), 'Missing or symlinked input: ' + str(path))
        require(sha(path) == expected, 'Hash mismatch: ' + str(path))

    def setup(self):
        require(re.fullmatch(r'[A-Za-z0-9_.:/+-]{1,200}', self.args.ticket) is not None,
                'Supply a noncredential root-granted queue reference')
        require(re.fullmatch(r'[0-9a-f]{64}', self.args.plan_sha256) is not None,
                'Exact reviewed plan hash required')
        self.pinned(self.args.plan, self.args.plan_sha256)
        self.plan = json.loads(Path(self.args.plan).read_text())
        require(self.plan['schema'] == 'p196-positive-target-direct-plan-v1', 'Plan schema differs')
        require(self.plan['status'] == 'PREPARED_NO_NATIVE_EXECUTION', 'Plan status differs')
        require(self.plan['limits'] == LIMITS, 'Resource limits differ')
        require(self.plan['allocator_environment'] == ALLOCATOR_ENV,
                'Reviewed allocator environment differs')
        require(set(self.plan['allowed_axioms']) == ALLOWED, 'Axiom policy differs')
        require(self.plan['controller_sha256'] == sha(__file__), 'Controller hash differs')
        require(len(self.plan['accepted']) == 120 and len(self.plan['targets']) == 5,
                'Reviewed120-accepted/five-target scope differs')
        require(sum(len(r['endpoints']) for r in self.plan['targets']) == 11,
                'Reviewed eleven-endpoint scope differs')
        allowed_output = Path(self.plan['output_parent']).resolve()
        require(self.work.parent == allowed_output and self.work != allowed_output,
                'Output must be a fresh direct child of the reviewed output parent')
        require(not self.work.exists(), 'Refusing existing output or silent restart')
        allowed_output.mkdir(parents=True, exist_ok=True)
        self.work.mkdir(exist_ok=False)
        self.owns_work = True
        self.record['allowed_cpus_before_launch'] = sorted(os.sched_getaffinity(0))
        require(self.args.cpu in os.sched_getaffinity(0), 'Requested CPU is not permitted')
        os.sched_setaffinity(0, {self.args.cpu})
        self.record['controller_cpu_affinity'] = sorted(os.sched_getaffinity(0))
        self.record['requested_modules'] = [r['module'] for r in self.plan['targets']]
        self.record['requested_endpoints'] = [e for r in self.plan['targets'] for e in r['endpoints']]
        self.record['environment'] = self.environment()
        self.save()
        self.pinned(self.plan['source_parser']['path'], self.plan['source_parser']['sha256'])
        spec = importlib.util.spec_from_file_location('p196_pinned_source_rules', self.plan['source_parser']['path'])
        self.rules = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.rules)
        self.validate_scope()
        self.check_integrity('initial_original_inputs', staged=False)
        self.root.mkdir()
        for row in self.plan['accepted']:
            self.link_exact(row['source_path'], self.root / row['source_relative'], row['source_sha256'])
            self.link_exact(row['object_path'], self.root / row['object_relative'], row['object_sha256'])
        for row in self.plan['targets']:
            self.copy_exact(row['snapshot_path'], self.root / row['source_relative'], row['source_sha256'])
        self.check_integrity('isolated_closure_staged', staged=True)

    def link_exact(self, source, destination, expected):
        self.pinned(source, expected)
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.exists(), 'Unexpected staged accepted pair: ' + str(destination))
        os.link(source, destination)
        self.pinned(destination, expected)
        require(os.path.samefile(source, destination), 'Accepted hardlink identity differs')
        # Never chmod a hardlinked accepted file: that would change its original.

    def copy_exact(self, source, destination, expected):
        self.pinned(source, expected)
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.exists(), 'Unexpected staged output: ' + str(destination))
        with Path(source).open('rb') as src, destination.open('xb') as dst:
            while True:
                self.remaining()
                block = src.read(1024 * 1024)
                if not block:
                    break
                dst.write(block)
        self.pinned(destination, expected)
        destination.chmod(0o444)

    def environment(self):
        tc = Path(self.plan['runtime']['sysroot'])
        return {'PATH': str(tc / 'bin') + ':/usr/bin:/bin',
                'LEAN_PATH': str(self.root), 'LEAN_SYSROOT': str(tc),
                'LEAN_NUM_THREADS': '1',
                'LD_LIBRARY_PATH': str(tc / 'lib/lean') + ':' + str(tc / 'lib'),
                'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', **ALLOCATOR_ENV}

    def validate_scope(self):
        accepted, targets = self.plan['accepted'], self.plan['targets']
        rows = accepted + targets
        names = [r['module'] for r in rows]
        require(len(names) == len(set(names)) == 125, 'Duplicate or missing module')
        all_names = set(names)
        for row in rows:
            name = row['module']
            require(NAME.fullmatch(name) is not None and name.startswith('P196.'), 'Invalid module name')
            require(row['source_relative'] == name.replace('.', '/') + '.lean', 'Source path differs')
            require(row['object_relative'] == name.replace('.', '/') + '.olean', 'Object path differs')
            require(all(not d.startswith('P196.') or d in all_names for d in row['imports']),
                    'Incomplete P196 source closure')
        emitted = {row['module'] for row in accepted}
        endpoints = []
        for row in targets:
            name = row['module']
            require(all(not d.startswith('P196.') or d in emitted for d in row['imports']),
                    'Target order would import an unaccepted object')
            require(not any(other.startswith(name + '.') for other in all_names),
                    'Checker prefix would include a descendant module')
            require(row['endpoints'] and all(NAME.fullmatch(e) for e in row['endpoints']),
                    'Invalid or empty endpoint registry')
            endpoints.extend(row['endpoints'])
            emitted.add(name)
        require(len(endpoints) == len(set(endpoints)), 'Duplicate endpoint')
        require(not (Path(self.plan['runtime']['sysroot']) / 'lib/lean/P196').exists(),
                'Unexpected P196 modules in runtime search path')

    def check_integrity(self, label, staged=True):
        started = time.monotonic()
        self.pinned(self.args.plan, self.args.plan_sha256)
        self.pinned(__file__, self.plan['controller_sha256'])
        for item in self.plan['controls'] + self.plan['runtime']['hashed_files']:
            self.pinned(item['path'], item['sha256'])
        for row in self.plan['accepted'] + self.plan['targets']:
            self.pinned(row['source_path'], row['source_sha256'])
            source = Path(row['source_path']).read_text()
            require(sorted(self.rules.imports(source)) == sorted(row['imports']),
                    'Source imports changed: ' + row['module'])
            if 'snapshot_path' in row:
                self.pinned(row['snapshot_path'], row['source_sha256'])
                stripped = self.rules.strip(source)
                require(not list(self.rules.banned_matches(stripped)), 'Banned proof token: ' + row['module'])
                require(not list(self.rules.meta_matches(stripped)), 'Disallowed metaprogramming: ' + row['module'])
            else:
                self.pinned(row['object_path'], row['object_sha256'])
                if staged:
                    require(os.path.samefile(row['source_path'], self.root / row['source_relative']),
                            'Accepted source hardlink identity differs')
                    require(os.path.samefile(row['object_path'], self.root / row['object_relative']),
                            'Accepted object hardlink identity differs')
            if staged:
                self.pinned(self.root / row['source_relative'], row['source_sha256'])
        objects = {r['module']: r['object_sha256'] for r in self.plan['accepted']}
        objects.update(self.produced)
        if staged:
            sources_found = {str(p.relative_to(self.root)) for p in (self.root / 'P196').rglob('*.lean')}
            objects_found = {str(p.relative_to(self.root)) for p in (self.root / 'P196').rglob('*.olean')}
            require(sources_found == {r['source_relative'] for r in self.plan['accepted'] + self.plan['targets']},
                    'Isolated source inventory differs')
            require(objects_found == {m.replace('.', '/') + '.olean' for m in objects},
                    'Isolated object inventory differs')
            for module, expected in objects.items():
                self.pinned(self.root / (module.replace('.', '/') + '.olean'), expected)
        self.record['integrity_checks'].append({
            'label': label, 'status': 'PASSED_HASH_AND_SOURCE_CHECKS_ONLY',
            'p196_sources': 125, 'accepted_original_objects': 120,
            'isolated_objects': len(objects) if staged else 0,
            'elapsed_seconds': time.monotonic() - started, 'at_utc': timestamp(),
        })
        self.save()

    def child_limits(self):
        resource.setrlimit(resource.RLIMIT_AS, (LIMITS['address_space_bytes'],) * 2)
        resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['stage_cpu_seconds'],) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {self.args.cpu})

    def kill_own_child(self):
        if self.child is not None and self.child.poll() is None:
            try:
                os.killpg(self.child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.child.wait(timeout=10)

    def run_stage(self, row, label, command, log):
        self.check_integrity(row['module'] + ':' + label + ':before')
        seconds = min(LIMITS['stage_wall_seconds'], self.remaining())
        started = time.monotonic()
        usage0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        step = {'stage': label, 'command': command, 'cwd': str(self.root),
                'status': 'RUNNING', 'started_at_utc': timestamp(),
                'log_path': str(log), 'wall_limit_seconds': seconds,
                'address_space_limit_bytes': LIMITS['address_space_bytes'],
                'cpu_limit_seconds': LIMITS['stage_cpu_seconds'], 'cpu_affinity': [self.args.cpu]}
        self.current['stages'].append(step)
        self.save()
        try:
            with log.open('xb') as stream:
                self.child = subprocess.Popen(command, cwd=self.root, env=self.environment(),
                    stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                    preexec_fn=self.child_limits, start_new_session=True)
                step['pid'] = self.child.pid
                self.save()
                stage_deadline = started + seconds
                while self.child.poll() is None:
                    remaining = min(stage_deadline - time.monotonic(), self.remaining())
                    if remaining <= 0:
                        step['status'] = 'STAGE_WALL_TIMEOUT'
                        self.kill_own_child()
                        break
                    try:
                        self.child.wait(timeout=min(15.0, remaining))
                    except subprocess.TimeoutExpired:
                        step['elapsed_seconds'] = time.monotonic() - started
                        self.save()
                step['exit_code'] = self.child.returncode
                if step['status'] == 'RUNNING':
                    step['status'] = 'EXIT_ZERO' if self.child.returncode == 0 else 'NONZERO_EXIT'
        except BaseException as exc:
            self.kill_own_child()
            step['status'] = 'INTERRUPTED_OR_EXCEPTION'
            step['exception_class'] = type(exc).__name__
            step['exception'] = str(exc)
            if self.child is not None:
                step['exit_code'] = self.child.returncode
            raise
        finally:
            usage1 = resource.getrusage(resource.RUSAGE_CHILDREN)
            step['elapsed_seconds'] = time.monotonic() - started
            step['child_user_seconds'] = usage1.ru_utime - usage0.ru_utime
            step['child_system_seconds'] = usage1.ru_stime - usage0.ru_stime
            step['cumulative_children_maxrss_kib'] = usage1.ru_maxrss
            if log.exists():
                step['log_sha256'] = sha(log)
                step['log_bytes'] = log.stat().st_size
            self.child = None
            self.save()
        require(step['status'] == 'EXIT_ZERO', label + ' failed for ' + row['module'])
        return log.read_text(encoding='utf-8', errors='replace')

    def gate(self):
        runtime = self.plan['runtime']
        for index, row in enumerate(self.plan['targets']):
            self.check_integrity(row['module'] + ':module_start')
            self.remaining()
            self.current = {'module': row['module'], 'source_sha256': row['source_sha256'],
                            'endpoints': row['endpoints'],
                            'status': 'INCOMPLETE_NOT_ACCEPTED', 'stages': []}
            self.record['targets'].append(self.current)
            self.save()
            directory = self.work / 'targets' / f'{index:02}_{row["module"].split(".")[-1]}'
            directory.mkdir(parents=True, exist_ok=False)
            obj = self.root / row['object_relative']
            require(not obj.exists(), 'New target already has an object')
            self.run_stage(row, 'strict_compile',
                [runtime['lean'], '-j1', '-DwarningAsError=true', '-o',
                 row['object_relative'], row['source_relative']], directory / 'strict.log')
            require(obj.is_file() and not obj.is_symlink(), 'Compile produced no regular object')
            object_sha = sha(obj)
            self.produced[row['module']] = object_sha
            self.current['object_sha256'] = object_sha
            self.current['object_bytes'] = obj.stat().st_size
            self.current['status'] = 'BUILT_REPLAY_AND_AUDIT_PENDING'
            self.save()
            replay_text = self.run_stage(row, 'official_same_object_replay',
                [runtime['checker'], '-v', row['module']], directory / 'replay.log')
            replayed = re.findall(r'^replaying\s+(.+)$', replay_text, re.M)
            require(replayed == [row['module']], 'Checker did not replay exactly the requested module')
            require(sha(obj) == object_sha, 'Object changed during official replay')
            self.current['replayed_modules'] = replayed
            self.current['status'] = 'BUILT_REPLAYED_IMPORTED_AUDIT_PENDING'
            self.save()
            audit = directory / 'Audit.lean'
            audit_text = 'import ' + row['module'] + '\n' + ''.join(
                '#print axioms ' + endpoint + '\n' for endpoint in row['endpoints'])
            audit.write_text(audit_text, encoding='utf-8')
            audit_sha = sha(audit)
            self.current['audit_source'] = str(audit)
            self.current['audit_source_sha256'] = audit_sha
            imported_text = self.run_stage(row, 'imported_endpoint_axiom_audit',
                [runtime['lean'], '-j1', '-DwarningAsError=true', str(audit)], directory / 'audit.log')
            require(sha(audit) == audit_sha and audit.read_text() == audit_text, 'Audit source changed')
            observed = parse_axioms(imported_text, row['endpoints'])
            require(sha(obj) == object_sha, 'Object changed during imported audit')
            self.check_integrity(row['module'] + ':all_three_stages_complete')
            obj.chmod(0o444)
            self.current.update(status='STRICT_REPLAY_IMPORTED_AUDIT_PASS',
                imported_endpoint_axioms=observed, same_object_across_all_stages=True)
            self.passed.append(row['module'])
            self.record['verified_prefix'] = list(self.passed)
            self.save()
            print(json.dumps({'module': row['module'], 'status': self.current['status'],
                              'object_sha256': object_sha}), flush=True)
            self.current = None
        self.check_integrity('whole_requested_chain_complete')
        self.record['status'] = 'DIRECT_STRICT_REPLAY_IMPORTED_AUDIT_PASS'
        self.record['verified_new_module_count'] = len(self.passed)
        self.record['imported_endpoint_count'] = sum(len(r['endpoints']) for r in self.plan['targets'])
        self.record['finished_at_utc'] = timestamp()
        self.save()

    def preserve_failure(self, exc):
        self.kill_own_child()
        self.record.update(status='STOPPED_FIRST_FAILURE_NOT_WHOLE_CHAIN_ACCEPTED',
                           error_class=type(exc).__name__, error=str(exc),
                           verified_prefix=list(self.passed), finished_at_utc=timestamp())
        if self.plan is not None:
            attempted = {r['module'] for r in self.record['targets']}
            self.record['not_attempted'] = [r['module'] for r in self.plan['targets']
                                           if r['module'] not in attempted]
        if self.current is not None and self.owns_work:
            name = self.current['module']
            self.current['status'] = 'FAILED_OR_INCOMPLETE_NOT_ACCEPTED'
            obj = self.root / (name.replace('.', '/') + '.olean')
            if obj.is_file() and not obj.is_symlink():
                digest = sha(obj)
                quarantine = self.work / 'quarantine' / (name.replace('.', '_') + '.olean')
                quarantine.parent.mkdir(exist_ok=True)
                require(not quarantine.exists(), 'Quarantine path already exists')
                obj.rename(quarantine)
                self.current['unaccepted_object_preserved'] = {
                    'path': str(quarantine), 'sha256': digest,
                    'bytes': quarantine.stat().st_size, 'accepted': False}
                self.produced.pop(name, None)
        if self.owns_work:
            self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', required=True)
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--ticket', required=True,
                        help='Root-granted queue reference only; never a private credential')
    args = parser.parse_args()
    controller = Controller(args)

    def interrupted(signum, _frame):
        raise GateFailure('Whole gate deadline or external interruption: signal ' + str(signum))

    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGALRM):
        signal.signal(signum, interrupted)
    signal.setitimer(signal.ITIMER_REAL, LIMITS['whole_gate_wall_seconds'])
    try:
        controller.setup()
        controller.gate()
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL, 0)
        controller.preserve_failure(exc)
        print(json.dumps({'status': controller.record['status'], 'error': str(exc),
                          'receipt': str(controller.receipt_path) if controller.owns_work else None}), flush=True)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        controller.kill_own_child()
    print(json.dumps({'status': controller.record['status'], 'receipt': str(controller.receipt_path),
                      'receipt_sha256': sha(controller.receipt_path)}), flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
