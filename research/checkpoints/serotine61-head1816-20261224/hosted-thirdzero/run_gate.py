#!/usr/bin/env python3
"""Isolated, serial source -> object -> official replay -> imported axiom gate.

Only --preflight-only is permitted in the preparation environment. The default
mode is for the explicitly dispatched hosted job. Every process stage is
bounded; all available receipts survive the first failure. No canonical or
whole-repository validation is claimed.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import traceback

sys.dont_write_bytecode = True
from lean_source import strip, imports, banned_matches, meta_matches


def now():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for data in iter(lambda: stream.read(1048576), b''):
            h.update(data)
    return h.hexdigest()


def identity(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.pending')
    with temp.open('w') as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    temp.replace(path)


def check_pin(path, pin):
    require(path.is_file() and not path.is_symlink(), 'Expected regular file: ' + str(path))
    got = identity(path)
    require(got['sha256'] == pin['sha256'] and got['bytes'] == pin['bytes'], 'Identity mismatch: ' + str(path))
    return got


def real_directory(path):
    path = path.absolute()
    require(path.is_dir(), 'Missing directory: ' + str(path))
    require(all(not p.is_symlink() for p in [path, *path.parents]), 'Directory symlink: ' + str(path))
    return path.resolve(strict=True)


def no_directory_links(root):
    for current, dirs, _ in os.walk(root, followlinks=False):
        for name in dirs:
            require(not (Path(current) / name).is_symlink(), 'Directory symlink below search path')


EXTRA_BYPASS = re.compile(r'(?<![\w\x27])(?:sorry|admit|axiom|native_decide|sorryAx|trustCompiler|ofReduceBool|skipKernelTC|addDecl|addAndCompile|modifyEnv|setEnv)(?![\w\x27])|set_option\s+(?:trustLevel|debug\.)')


def policy(text, label):
    clean = strip(text)
    bad = list(banned_matches(clean)) + list(meta_matches(clean)) + list(EXTRA_BYPASS.finditer(clean))
    require(not bad, 'Static proof policy violation: ' + label)
    return clean


def declaration_inventory(text, label):
    clean = policy(text, label)
    namespaces = re.findall(r'^\s*namespace\s+([\w.]+)\s*$', clean, re.M)
    declarations = re.findall(r'^(?:(private|protected)\s+)?theorem\s+([\w\x27]+)\b', clean, re.M)
    require(len(declarations) == len(re.findall(r'\btheorem\b', clean)), 'Uninventoried theorem syntax: ' + label)
    if not namespaces and not declarations:
        return {'public': [], 'private': []}
    require(len(namespaces) == 1, 'Endpoint inventory requires the single reviewed namespace: ' + label)
    public = [namespaces[0] + '.' + name for visibility, name in declarations if visibility != 'private']
    private = [namespaces[0] + '.' + name for visibility, name in declarations if visibility == 'private']
    require(len(set(public + private)) == len(declarations), 'Duplicate theorem names: ' + label)
    return {'public': public, 'private': private}


def verify_package(package, checkpoint, manifest):
    variants = {'inverse_minimal5': (77, 5, 23, 19), 'forward_split158': (78, 158, 199, 0), 'inverse_minimal3': (79, 3, 12, 7), 'thirdzero_minimal4': (79, 4, 22, 2)}
    require(manifest['gate_variant'] in variants, 'Unknown frozen continuation scope')
    accepted_count, module_count, public_count, private_count = variants[manifest['gate_variant']]
    if manifest['gate_variant'] == 'thirdzero_minimal4':
        require([t['module'] for t in manifest['ordered_targets']] == [
            'P196.N228ClosingPair1816.FiniteTailCarry',
            'P196.N228ClosingPair1816.ThirdZero',
            'P196.N228ClosingPair1816.OddFourthBound',
            'P196.N228ClosingPair1816.OddFourthStrict'], 'Wrong third-zero targets')
    if manifest['gate_variant'] == 'inverse_minimal3':
        require([t['module'] for t in manifest['ordered_targets']] == [
            'P196.N228ClosingPair1816.ThirdNine',
            'P196.N228ClosingPair1816.ThirdNineExcludedScalar',
            'P196.N228ClosingPair1816.ThirdNineExcluded'], 'Wrong minimal-three continuation targets')
    require(manifest['accepted_dependency_count'] == accepted_count, 'Wrong accepted dependency count')
    require(manifest['new_module_count'] == module_count, 'Wrong new module count')
    require(manifest['reconstructed_dependency_count'] == 0, 'Continuation must not reconstruct accepted dependencies')
    for name, pin in manifest['controls'].items():
        check_pin(package / name, pin)
    for frozen in manifest['source_checkpoint_manifests']:
        check_pin(checkpoint / frozen['path'], frozen)
    for name, pin in manifest['additional_provenance'].items():
        check_pin(package / name, pin)
    observed = set()
    expected_members = {}
    for bundle in manifest['bundles']:
        check_pin(package / bundle['path'], bundle)
        require(not set(expected_members) & set(bundle['members']), 'Overlapping dependency bundles')
        expected_members.update(bundle['members'])
        with tarfile.open(package / bundle['path'], 'r:gz') as archive:
            for member in archive:
                name = member.name
                require(member.isfile() and not member.issym() and not member.islnk(), 'Nonregular dependency archive member')
                require(not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts, 'Unsafe archive path')
                require(name in bundle['members'] and name not in observed, 'Unexpected or duplicated archive member: ' + name)
                pin = bundle['members'][name]
                require(member.size == pin['bytes'], 'Archive size mismatch: ' + name)
                stream = archive.extractfile(member)
                require(stream is not None, 'Unreadable archive member')
                data = stream.read()
                require(hashlib.sha256(data).hexdigest() == pin['sha256'], 'Archive hash mismatch: ' + name)
                if name.endswith('.lean'):
                    policy(data.decode(), name)
                observed.add(name)
    require(observed == set(expected_members), 'Incomplete dependency bundle')
    available = {record['module'] for record in manifest['accepted_dependencies']}
    require(len(available) == accepted_count, 'Duplicate accepted modules')
    require(not available & {target['module'] for target in manifest['ordered_targets']}, 'Accepted target would be rebuilt')
    require(len(manifest['ordered_targets']) == module_count, 'Wrong frozen target count')
    for record in manifest['accepted_dependencies']:
        for kind in ['source', 'object']:
            require(expected_members[record['bundle_' + kind]] == {
                'sha256': record[kind + '_sha256'], 'bytes': record[kind + '_bytes']}, 'Accepted pair pin mismatch')
    new_theorems = 0
    new_private_theorems = 0
    for target in manifest['ordered_targets']:
        source = checkpoint / target['checkpoint_source']
        check_pin(source, target['source'])
        text = source.read_text()
        declarations = declaration_inventory(text, target['module'])
        require(declarations['public'] == target['endpoints'], 'Public endpoint inventory changed')
        require(declarations['private'] == target['private_helper_user_names'], 'Private helper inventory changed')
        require(imports(text) == target['imports'], 'Import inventory changed')
        require(all(not dep.startswith('P196.') or dep in available for dep in target['imports']), 'Missing or future import')
        available.add(target['module'])
        if target['role'] == 'new_research':
            new_theorems += len(target['endpoints'])
            new_private_theorems += len(target['private_helper_user_names'])
    require(new_theorems == public_count, 'Incorrect new public theorem inventory')
    require(new_private_theorems == private_count, 'Incorrect new private theorem inventory')
    return {'status': 'PASS_STATIC_IDENTITY_POLICY_ONLY', 'dependency_pairs': accepted_count,
            'new_theorem_endpoints': new_theorems, 'new_private_theorems': new_private_theorems,
            'native_executions': 0,
            'manifest': identity(package / 'manifest.json'), 'checked_utc': now()}


class Gate:
    def __init__(self, args, manifest):
        self.args = args
        self.manifest = manifest
        self.output = args.output.absolute()
        require(not self.output.exists(), 'Output directory must be fresh; no implicit continuation')
        self.output.mkdir(parents=True)
        real_directory(self.output)
        self.start = time.monotonic()
        self.limit = manifest['limits']
        self.cpu = min(os.sched_getaffinity(0))
        self.cgroup = real_directory(args.cgroup)
        self.child = None
        self.stages = []
        self.module_records = [{**r, 'status': 'NOT_STARTED'} for r in manifest['ordered_targets']]
        self.report = {'schema': 'p196-serotine61-continuation-hosted-execution/v1', 'status': 'RUNNING',
                       'scope': manifest['scope'], 'p196_decided': False, 'started_utc': now(),
                       'manifest': identity(args.package_dir / 'manifest.json'),
                       'argv': sys.argv, 'pid': os.getpid(), 'cpu': self.cpu, 'limits': self.limit,
                       'github_sha': os.environ.get('GITHUB_SHA'), 'github_run_id': os.environ.get('GITHUB_RUN_ID'),
                       'github_run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
                       'cgroup': str(self.cgroup), 'stages': self.stages, 'modules': self.module_records,
                       'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
                       'prior_verified_pairs_reused': manifest['accepted_dependency_count'],
                       'prior_completed_stages_preserved': manifest['reuse_policy'],
                       'new_theorem_endpoints_accepted': 0, 'new_modules_accepted': 0,
                       'new_private_helpers_replayed': 0, 'old_reconstructions_new_mathematical_credit': False}
        self.save()
        expected = {'memory.max': str(self.limit['cgroup_memory_max_bytes']), 'memory.swap.max': '0',
                    'cpu.max': '100000 100000', 'memory.oom.group': '1'}
        for name, value in expected.items():
            require((self.cgroup / name).read_text().strip() == value, 'Wrong cgroup limit: ' + name)
        require(not (self.cgroup / 'cgroup.procs').read_text().strip(), 'Dedicated cgroup already occupied')
        self.report['actual_cgroup_limits'] = expected
        self.save()

    def save(self):
        atomic_json(self.output / 'execution.json', self.report)

    def child_limits(self):
        resource.setrlimit(resource.RLIMIT_AS, (self.limit['address_space_max_bytes'],) * 2)
        resource.setrlimit(resource.RLIMIT_CPU, (self.limit['cpu_seconds_per_process'],) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {self.cpu})
        (self.cgroup / 'cgroup.procs').write_text(str(os.getpid()))

    def stage(self, label, command, cwd, env, mathematical_kind=None, watched=None):
        remaining = self.limit['overall_soft_seconds'] - (time.monotonic() - self.start)
        require(remaining >= self.limit['wall_seconds_per_stage'], 'Overall preservation deadline reached before next stage')
        require(self.child is None, 'Overlapping process stages')
        number = len(self.stages)
        filename = f'{number:03d}_{label}'
        log = self.output / 'logs' / (filename + '.log')
        log.parent.mkdir(exist_ok=True)
        receipt = {'label': label, 'status': 'RUNNING', 'started_utc': now(), 'command': [str(v) for v in command],
                   'cwd': str(cwd), 'environment': {k: env.get(k) for k in
                   ['LEAN_SYSROOT', 'LEAN_PATH', 'LEAN_NUM_THREADS', 'PATH', 'LD_LIBRARY_PATH', 'LAKE_JOBS']},
                   'cpu_affinity': [self.cpu], 'mathematical_kind': mathematical_kind,
                   'log': str(log.relative_to(self.output)), 'watched_before': {}, 'exit_code': None}
        for path in watched or []:
            receipt['watched_before'][str(path)] = identity(path)
        self.stages.append(receipt)
        stage_path = self.output / 'receipts' / (filename + '.json')
        atomic_json(stage_path, receipt)
        self.save()
        started = time.monotonic()
        try:
            with log.open('wb') as stream:
                self.child = subprocess.Popen([str(v) for v in command], cwd=cwd, env=env,
                                              stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                                              start_new_session=True, preexec_fn=self.child_limits)
                receipt['pid'] = self.child.pid
                atomic_json(stage_path, receipt)
                self.save()
                try:
                    returncode = self.child.wait(timeout=self.limit['wall_seconds_per_stage'])
                    receipt['timed_out'] = False
                except subprocess.TimeoutExpired:
                    receipt['timed_out'] = True
                    os.killpg(self.child.pid, signal.SIGKILL)
                    returncode = self.child.wait()
                receipt['exit_code'] = returncode
                receipt['status'] = 'PASS' if returncode == 0 and not receipt['timed_out'] else 'FAIL'
        except BaseException as exc:
            receipt['status'] = 'FAIL'
            receipt['error'] = repr(exc)
            if self.child is not None and self.child.poll() is None:
                os.killpg(self.child.pid, signal.SIGKILL)
                receipt['exit_code'] = self.child.wait()
            raise
        finally:
            self.child = None
            receipt['finished_utc'] = now()
            receipt['elapsed_seconds'] = time.monotonic() - started
            receipt['watched_after'] = {str(p): identity(p) for p in watched or [] if p.is_file()}
            receipt['watched_unchanged'] = receipt['watched_before'] == receipt['watched_after']
            if not receipt['watched_unchanged']:
                receipt['status'] = 'FAIL'
                receipt['identity_error'] = 'A watched source/object changed during the stage'
            receipt['log_identity'] = identity(log) if log.exists() else None
            receipt['cgroup_memory_events'] = (self.cgroup / 'memory.events').read_text()
            receipt['cgroup_cpu_stat'] = (self.cgroup / 'cpu.stat').read_text()
            atomic_json(stage_path, receipt)
            self.save()
            print(json.dumps({'stage': label, 'status': receipt['status'], 'exit_code': receipt['exit_code'],
                              'seconds': receipt['elapsed_seconds']}), flush=True)
        require(receipt['status'] == 'PASS', 'Stage failed: ' + label)
        require(not (self.cgroup / 'cgroup.procs').read_text().strip(), 'Stage left subprocesses alive')
        return log

    def execute(self):
        package = self.args.package_dir
        checkpoint = self.args.checkpoint_dir
        self.report['preflight'] = verify_package(package, checkpoint, self.manifest)
        inputs = self.output / 'inputs'
        inputs.mkdir()
        shutil.copyfile(package / 'manifest.json', inputs / 'manifest.json')
        for name in self.manifest['controls']:
            shutil.copyfile(package / name, inputs / name)
        for name in self.manifest['additional_provenance']:
            destination = inputs / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(package / name, destination)
        for descriptor in self.manifest['bundles']:
            bundle = package / descriptor['path']
            shutil.copyfile(bundle, inputs / bundle.name)
            with tarfile.open(bundle, 'r:gz') as archive:
                for member in archive:
                    destination = self.output / member.name
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    with archive.extractfile(member) as source, destination.open('xb') as target:
                        shutil.copyfileobj(source, target)
                    check_pin(destination, descriptor['members'][member.name])
                    destination.chmod(0o444)
        dependencies = real_directory(self.output / 'dependencies')
        lean_root = self.output / 'lean'
        lean_root.mkdir()
        accepted_import_paths = []
        for record in self.manifest['accepted_dependencies']:
            for kind in ['source', 'object']:
                original = self.output / record['bundle_' + kind]
                imported = lean_root / record[kind + '_relative']
                imported.parent.mkdir(parents=True, exist_ok=True)
                os.link(original, imported)
                check_pin(imported, {'sha256': record[kind + '_sha256'],
                                     'bytes': record[kind + '_bytes']})
                require(os.path.samefile(original, imported), 'Accepted import hardlink identity failed')
                accepted_import_paths.append(imported)
        self.report['accepted_dependency_materialization'] = {
            'mode': 'EXACT_ACCEPTED_HARDLINKS_IN_SINGLE_P196_IMPORT_ROOT',
            'pairs': self.manifest['accepted_dependency_count'], 'files': len(accepted_import_paths), 'root': str(lean_root),
            'original_dependency_archive_unchanged': True, 'mathematical_compilations': 0}
        self.save()
        for target in self.module_records:
            destination = lean_root / target['materialized_source']
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(checkpoint / target['checkpoint_source'], destination)
            check_pin(destination, target['source'])
            destination.chmod(0o444)
        tools = self.args.tools_dir.absolute()
        require(not tools.exists(), 'Tool directory must be fresh')
        tools.mkdir(parents=True)
        real_directory(tools)
        base_env = {k: v for k, v in os.environ.items() if k not in
                    ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_OPTS', 'LEAN_CC', 'LEAN_CXX', 'LD_PRELOAD', 'LD_LIBRARY_PATH']}
        base_env.update(LEAN_NUM_THREADS='1', LAKE_JOBS='1', OMP_NUM_THREADS='1', LC_ALL='C.UTF-8')
        rt = self.manifest['official_runtime']
        archive_path = tools / rt['archive']['name']
        self.stage('runtime_download', ['curl', '--fail', '--location', '--retry', '2', '--output', archive_path,
                                        rt['official_url']], tools, base_env)
        check_pin(archive_path, rt['archive'])
        self.stage('runtime_extract', ['tar', '--zstd', '-xf', archive_path, '-C', tools], tools, base_env)
        toolchain = real_directory(tools / 'lean-4.19.0-linux')
        for name, expected in rt['pinned_executables'].items():
            require(digest(toolchain / name) == expected, 'Official runtime executable identity changed')
        env = dict(base_env)
        env.update(LEAN_SYSROOT=str(toolchain), PATH=str(toolchain / 'bin') + ':/usr/local/bin:/usr/bin:/bin',
                   LD_LIBRARY_PATH=str(toolchain / 'lib/lean') + ':' + str(toolchain / 'lib'))
        lean = toolchain / 'bin/lean'
        lake = toolchain / 'bin/lake'
        version_log = self.stage('runtime_version', [lean, '--version'], tools, env)
        require(version_log.read_text().strip() == rt['version'], 'Wrong official Lean version')
        self.report['runtime'] = {'archive': identity(archive_path), 'lean': identity(lean), 'lake': identity(lake),
                                  'version': version_log.read_text().strip(), 'toolchain_path': str(toolchain)}
        self.save()
        checker_root = tools / 'official_checker_source'
        checker_root.mkdir()
        self.stage('checker_git_init', ['git', 'init', '--quiet'], checker_root, env)
        checker_pin = self.manifest['official_checker']
        self.stage('checker_git_fetch', ['git', '-c', 'protocol.file.allow=never', 'fetch', '--depth=1',
                   checker_pin['repository_url'], checker_pin['commit']], checker_root, env)
        self.stage('checker_git_checkout', ['git', 'checkout', '--detach', 'FETCH_HEAD'], checker_root, env)
        head_log = self.stage('checker_git_identity', ['git', 'rev-parse', 'HEAD'], checker_root, env)
        require(head_log.read_text().strip() == checker_pin['commit'], 'Wrong official checker commit')
        for name, pin in checker_pin['source_files_from_prior_pinned_export'].items():
            check_pin(checker_root / name, pin)
        require((checker_root / 'lean-toolchain').read_text().strip() == checker_pin['toolchain'], 'Wrong checker toolchain')
        self.stage('checker_tool_build', [lake, '--no-cache', 'build', checker_pin['build_target']], checker_root, env,
                   watched=[checker_root / name for name in checker_pin['source_files_from_prior_pinned_export']])
        executable = checker_root / '.lake/build/bin/lean4checker'
        require(executable.is_file(), 'Checker build produced no executable')
        preserved_checker = self.output / 'tool' / 'lean4checker'
        preserved_checker.parent.mkdir()
        shutil.copyfile(executable, preserved_checker)
        preserved_checker.chmod(0o555)
        require(identity(executable) == identity(preserved_checker), 'Checker preservation changed bytes')
        self.report['checker'] = {'commit': checker_pin['commit'], 'actual_binary': identity(preserved_checker),
                                  'path': str(preserved_checker.relative_to(self.output)),
                                  'prior_binary_sha256_for_provenance_only': checker_pin['prior_binary_sha256_for_provenance_only']}
        roots = [real_directory(lean_root), real_directory(toolchain / 'lib/lean')]
        for path in roots:
            no_directory_links(path)
        env['LEAN_PATH'] = ':'.join(map(str, roots))
        self.report['fixed_lean_path'] = list(map(str, roots))
        self.save()
        immutable = [preserved_checker, lean, lake]
        immutable += accepted_import_paths
        immutable += [lean_root / record['materialized_source'] for record in self.module_records]
        audits = self.output / 'audits'
        audits.mkdir()
        for index, target in enumerate(self.module_records):
            module = target['module']
            label = module.replace('.', '_')
            source = lean_root / target['materialized_source']
            obj = lean_root / target['materialized_object']
            require(not obj.exists(), 'Preexisting target object: ' + module)
            target['status'] = 'COMPILING'
            self.save()
            self.stage(label + '_compile', [lean, '-j1', '-DwarningAsError=true', '-DElab.async=false',
                        '-o', obj, source], lean_root, env,
                       'dependency_reconstruction' if target['role'] == 'existing_dependency_reconstruction' else 'new_compile', immutable)
            require(obj.is_file() and not obj.is_symlink(), 'Compilation produced no regular object')
            target['actual_object'] = identity(obj)
            if 'historical_object_reference' in target:
                old = target['historical_object_reference']
                target['original_object_reproduced_exactly'] = (
                    target['actual_object']['sha256'] == old['sha256'] and
                    ('bytes' not in old or target['actual_object']['bytes'] == old['bytes']))
                target['reconstruction_policy'] = 'Exact accepted source, freshly verified actual object; zero new theorem credit. Historical object equality is recorded, not assumed.'
            target['status'] = 'REPLAYING'
            self.save()
            watched = immutable + [obj]
            self.stage(label + '_official_replay', [preserved_checker, '--verbose', module], lean_root, env,
                       'same_object_official_replay', watched)
            target['status'] = 'AUDITING'
            self.save()
            audit = audits / f'{index:02d}_{label}.lean'
            audit_text = 'import ' + module + '\n\n' + ''.join('#print axioms ' + name + '\n' for name in target['endpoints'])
            audit.write_text(audit_text)
            audit.chmod(0o444)
            audit_log = self.stage(label + '_imported_axiom_audit', [lean, '-j1', '-DwarningAsError=true',
                                   '-DElab.async=false', audit], lean_root, env, 'imported_endpoint_axiom_audit', watched + [audit])
            output = audit_log.read_text()
            pattern = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
            results = {}
            for match in pattern.finditer(output):
                name, axioms = match.groups()
                require(name not in results, 'Duplicate axiom audit output: ' + name)
                values = [value.strip() for value in (axioms or '').split(',') if value.strip()]
                require(set(values) <= set(self.manifest['axiom_allowlist']), 'Unapproved axiom dependency: ' + name)
                results[name] = values
            require(set(results) == set(target['endpoints']), 'Missing or unexpected imported axiom audit endpoint: ' + module)
            require(identity(obj) == target['actual_object'], 'Target object changed after audit')
            target['axiom_audit'] = results
            target['audit_source'] = identity(audit)
            target['status'] = ('PASS_FRESHLY_VERIFIED_DEPENDENCY_RECONSTRUCTION'
                                if target['role'] == 'existing_dependency_reconstruction' else 'PASS_NEW_MODULE')
            target['private_helpers_replayed'] = len(target['private_helper_user_names'])
            target['private_audit_policy'] = 'Private declarations are included in official full-module replay; imported public endpoint audits include their transitive axiom dependencies. Source visibility is unchanged.'
            target['finished_utc'] = now()
            immutable.append(obj)
            if target['role'] == 'new_research':
                self.report['new_modules_accepted'] += 1
                self.report['new_theorem_endpoints_accepted'] += len(target['endpoints'])
                self.report['new_private_helpers_replayed'] += len(target['private_helper_user_names'])
            self.save()
        self.report['status'] = self.manifest['success_status']
        self.report['accepted_dependency_pairs_unchanged'] = True
        self.report['canonical_repository_gate'] = False
        self.save()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package-dir', type=Path, required=True)
    parser.add_argument('--checkpoint-dir', type=Path, required=True)
    parser.add_argument('--preflight-only', action='store_true')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--tools-dir', type=Path)
    parser.add_argument('--cgroup', type=Path)
    args = parser.parse_args()
    args.package_dir = real_directory(args.package_dir)
    args.checkpoint_dir = real_directory(args.checkpoint_dir)
    manifest = json.loads((args.package_dir / 'manifest.json').read_text())
    if args.preflight_only:
        print(json.dumps(verify_package(args.package_dir, args.checkpoint_dir, manifest), indent=2))
        return 0
    require(args.output is not None and args.tools_dir is not None and args.cgroup is not None, 'Hosted output/tools/cgroup arguments required')
    existed = args.output.exists()
    try:
        gate = Gate(args, manifest)
    except BaseException as exc:
        if not existed and args.output.is_dir():
            report_path = args.output / 'execution.json'
            report = json.loads(report_path.read_text()) if report_path.exists() else {}
            report.update(status='FAIL_CONTROLLER_INITIALIZATION_NO_MATHEMATICAL_PROCESS',
                          error=repr(exc), finished_utc=now(), traceback=traceback.format_exc())
            atomic_json(report_path, report)
        raise

    def interrupted(signum, frame):
        raise RuntimeError('Controller received signal ' + str(signum))

    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        gate.execute()
        return 0
    except BaseException as exc:
        gate.report['status'] = 'FAIL_STOPPED_AT_FIRST_FAILURE'
        gate.report['error'] = repr(exc)
        gate.report['traceback'] = traceback.format_exc()
        for target in gate.module_records:
            if target['status'] in {'COMPILING', 'REPLAYING', 'AUDITING'}:
                target['status'] = 'FAILED_INCOMPLETE_NOT_ACCEPTED'
        return 1
    finally:
        gate.report['finished_utc'] = now()
        gate.report['elapsed_seconds'] = time.monotonic() - gate.start
        gate.save()


if __name__ == '__main__':
    raise SystemExit(main())
