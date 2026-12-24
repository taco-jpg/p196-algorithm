#!/usr/bin/env python3
"""Frozen OriginalThird gate. Validation starts no subprocess; execution is hosted only."""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib, json, math, os, re, resource, shutil, signal, stat, subprocess, sys, tarfile, time, traceback
from pathlib import Path, PurePosixPath
MODULE = 'P196.X07FourStep.OriginalThird'
SOURCE = 'd67cb86eb367448a6c483bb21a053b4d62570b867d5d333661fb1c73dc2e721b'
PARENT_PLAN = 'f5bcfd5342cde74e935cb35ddf4586712498d200bfbc4affc5c2ae5836eda70c'
MAX_INPUT, AS_LIMIT, STAGE_SECONDS, SETUP_SECONDS = 512 * 1024**2, 2 * 1024**3, 1200, 1200
SHA_RE = re.compile(r'[0-9a-f]{64}\Z')
NAME_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z')
class GateError(RuntimeError):
    pass
def require(ok, message):
    if not ok: raise GateError(message)
def utc(): return datetime.now(timezone.utc).isoformat()
def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''): h.update(block)
    return h.hexdigest()
def save_json(path, value):
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('w', encoding='utf-8') as f:
        json.dump(value, f, indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
    os.replace(temporary, path)
def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key); result[key] = value
    return result
def read_json(raw):
    result = json.loads(raw, object_pairs_hook=unique_keys)
    require(isinstance(result, dict), 'Expected a JSON object'); return result
def safe_path(value):
    require(isinstance(value, str) and bool(value), 'Invalid archive path')
    require('\\' not in value and '\x00' not in value, 'Invalid archive path')
    p = PurePosixPath(value)
    require(not p.is_absolute() and '..' not in p.parts and str(p) == value and value != '.', 'Unsafe archive path: ' + value)
    return value
def regular(path):
    try: return stat.S_ISREG(path.lstat().st_mode)
    except FileNotFoundError: return False

def check_contract(c):
    require(c['schema'] == 'serotine19.hosted-original-third.v1', 'Wrong schema')
    require(c['module'] == MODULE and c['source_sha256'] == SOURCE and c['source_bytes'] == 20689, 'Wrong target pin')
    require(c['parent_native_plan_sha256'] == PARENT_PLAN, 'Wrong original plan')
    require(c['target_source_path'] == 'lean/' + MODULE.replace('.', '/') + '.lean', 'Wrong target path')
    require(len(c['accepted_imports']) == 33, 'Exactly 33 accepted imports required')
    require(len(c['endpoints']) == len(set(c['endpoints'])) == 25, 'Exactly 25 unique endpoints required')
    require(all(NAME_RE.fullmatch(n) for n in c['endpoints']), 'Invalid endpoint')
    names = []
    for row in c['accepted_imports']:
        name = row['module']
        require(NAME_RE.fullmatch(name) and name != MODULE, 'Invalid import module')
        require(name.split('.')[0] not in {'Init', 'Lean', 'Std', 'Lake'}, 'Stdlib shadow forbidden')
        for kind, extension in [('source', '.lean'), ('object', '.olean')]:
            require(row[kind + '_path'] == 'lean/' + name.replace('.', '/') + extension, 'Wrong import path')
            require(SHA_RE.fullmatch(row[kind + '_sha256']), 'Invalid pinned hash')
            require(type(row[kind + '_bytes']) is int and row[kind + '_bytes'] >= 0, 'Invalid pinned size')
        names.append(name)
    require(len(names) == len(set(names)), 'Duplicate accepted module')
    require(c['checker']['mode'] == 'build_pinned_official_source', 'Wrong checker mode')
    require(c['checker']['expected_rebuilt_binary_sha256'] is None, 'Cannot assume old rebuilt-binary identity')
    require(c['canonical_gate'] is False and c['p196_decided'] is False, 'Invalid scope claim')

def payload_records(m, c):
    for key in ['schema', 'parent_native_plan_sha256', 'module', 'target_source_path', 'source_sha256',
                'source_bytes', 'endpoints', 'accepted_imports', 'toolchain', 'checker', 'resource_limits',
                'allowed_axioms', 'canonical_gate', 'p196_decided']:
        require(m.get(key) == c[key], 'Input differs from frozen contract: ' + key)
    records = {}
    def add(path, digest, size, kind):
        path = safe_path(path)
        require(path not in records and path != 'input-manifest.json', 'Duplicate payload path')
        require(isinstance(digest, str) and SHA_RE.fullmatch(digest), 'Invalid file hash')
        require(type(size) is int and 0 <= size <= MAX_INPUT, 'Invalid file size')
        records[path] = {'path': path, 'sha256': digest, 'bytes': size, 'kind': kind}
    add(c['target_source_path'], c['source_sha256'], c['source_bytes'], 'target_source')
    for row in c['accepted_imports']:
        for kind in ['source', 'object']:
            add(row[kind + '_path'], row[kind + '_sha256'], row[kind + '_bytes'], 'accepted_' + kind)
    allowed_traces = {'lean/' + r['module'].replace('.', '/') + '.trace' for r in c['accepted_imports']}
    for row in m.get('traces', []):
        require(row['path'] in allowed_traces, 'Trace does not belong to an accepted module')
        add(row['path'], row['sha256'], row['bytes'], 'accepted_trace')
    for row in m.get('evidence', []):
        require(row['path'].startswith('evidence/'), 'Evidence must stay outside the Lean search root')
        add(row['path'], row['sha256'], row['bytes'], 'evidence')
    require(sum(r['bytes'] for r in records.values()) <= MAX_INPUT, 'Expanded input too large')
    return records

def verify_bundle(archive, digest, c, output, destination=None):
    require(SHA_RE.fullmatch(digest), 'Invalid archive hash')
    require(regular(archive) and archive.stat().st_size <= MAX_INPUT, 'Invalid input archive')
    require(sha(archive) == digest, 'Archive SHA256 mismatch')
    with tarfile.open(archive, 'r:gz') as bundle:
        members = bundle.getmembers()
        require(len(members) <= 10000, 'Too many archive members')
        seen = set()
        for member in members:
            name = safe_path(member.name.rstrip('/') if member.isdir() else member.name)
            require(name not in seen, 'Duplicate tar member: ' + name); seen.add(name)
            require(member.isdir() or member.isfile(), 'Links and special tar entries forbidden')
        headers = [x for x in members if x.name == 'input-manifest.json']
        require(len(headers) == 1 and headers[0].isfile() and headers[0].size <= 2 * 1024**2,
                'One small regular input-manifest.json required')
        with bundle.extractfile(headers[0]) as f: raw = f.read()
        (output / 'input-manifest.json').write_bytes(raw)
        manifest = read_json(raw); records = payload_records(manifest, c)
        allowed_dirs = {str(p) for name in records for p in PurePosixPath(name).parents if str(p) != '.'}
        files_seen = set()
        if destination is not None: destination.mkdir(parents=True, exist_ok=False)
        for member in members:
            if member.isdir():
                require(member.name.rstrip('/') in allowed_dirs, 'Undeclared tar directory'); continue
            if member.name == 'input-manifest.json': continue
            require(member.name in records, 'Undeclared payload file: ' + member.name)
            row = records[member.name]
            require(member.size == row['bytes'], 'Tar size mismatch: ' + member.name)
            h, count, target = hashlib.sha256(), 0, None
            try:
                if destination is not None:
                    path = destination / member.name; path.parent.mkdir(parents=True, exist_ok=True)
                    target = path.open('xb')
                with bundle.extractfile(member) as f:
                    for block in iter(lambda: f.read(1024 * 1024), b''):
                        count += len(block); require(count <= row['bytes'], 'Oversized extracted file'); h.update(block)
                        if target is not None: target.write(block)
            finally:
                if target is not None: target.close()
            require(count == row['bytes'] and h.hexdigest() == row['sha256'], 'Payload hash mismatch: ' + member.name)
            files_seen.add(member.name)
        require(files_seen == set(records), 'Missing declared input file')
    result = {'status': 'PASS_INPUT_HASHES', 'archive_sha256': digest, 'archive_bytes': archive.stat().st_size,
              'manifest_sha256': hashlib.sha256(raw).hexdigest(), 'payload_files': list(records.values()),
              'restored': destination is not None}
    save_json(output / 'input-validation.json', result)
    return result

class Gate:
    def __init__(self, output, contract, cpu):
        self.output, self.contract, self.cpu = output, contract, cpu
        self.receipt = {'status': 'RUNNING', 'started_at_utc': utc(), 'phase': 'input',
                        'module': contract['module'], 'source_sha256': contract['source_sha256'],
                        'endpoints': contract['endpoints'], 'accepted_import_count': 33,
                        'canonical_gate': False, 'p196_decided': False,
                        'resource_limits': dict(contract['resource_limits'], selected_cpu=cpu), 'stages': []}
        self.save()
    def save(self): save_json(self.output / 'receipt.json', self.receipt)
    def stage(self, name, command, cwd, env, seconds=STAGE_SECONDS):
        require(seconds > 0, 'Setup wall-time budget exhausted')
        stage = {'name': name, 'command': command, 'cwd': str(cwd), 'status': 'RUNNING',
                 'started_at_utc': utc(), 'wall_limit_seconds': seconds,
                 'address_space_bytes_per_process': AS_LIMIT,
                 'cpu_limit_seconds_per_process': min(STAGE_SECONDS, max(1, math.ceil(seconds))),
                 'cpu_affinity': [self.cpu], 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'], 'log': name + '.log'}
        self.receipt['stages'].append(stage)
        stage_path = self.output / (name + '.json')
        save_json(stage_path, stage); self.save()
        started, process, error = time.monotonic(), None, None
        def child_limits():
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (AS_LIMIT, AS_LIMIT))
            limit = stage['cpu_limit_seconds_per_process']
            resource.setrlimit(resource.RLIMIT_CPU, (limit, limit))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        try:
            print('Starting ' + name, flush=True)
            with (self.output / stage['log']).open('wb') as log:
                process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                           stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
                                           preexec_fn=child_limits)
                next_heartbeat = started + 30
                while process.poll() is None:
                    now = time.monotonic()
                    if now - started >= seconds:
                        stage['stop_reason'] = 'WALL_TIMEOUT'
                        raise GateError(name + ' exceeded its wall-time limit')
                    if now >= next_heartbeat:
                        print(name + ' still running (' + str(int(now - started)) + 's)', flush=True)
                        next_heartbeat = now + 30
                    time.sleep(min(0.5, max(0.01, seconds - (now - started))))
                stage['returncode'], stage['stop_reason'] = process.returncode, 'EXIT'
                stage['status'] = 'PASS' if process.returncode == 0 else 'PROCESS_FAILED'
        except BaseException as exc:
            error = exc; stage['status'] = 'STAGE_FAILED'
            stage.setdefault('stop_reason', 'INTERRUPTED' if isinstance(exc, (KeyboardInterrupt, InterruptedError)) else 'EXCEPTION')
            stage['failure_reason'] = str(exc)
        finally:
            if process is not None and process.poll() is None:
                try: os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError: pass
                try: process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    try: os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError: pass
                    process.wait(timeout=3)
            if process is not None: stage['returncode'] = process.returncode
            stage['finished_at_utc'], stage['wall_seconds'] = utc(), time.monotonic() - started
            log_path = self.output / stage['log']
            if log_path.exists(): stage.update(log_sha256=sha(log_path), log_bytes=log_path.stat().st_size)
            save_json(stage_path, stage); self.save()
        if error is not None: raise GateError(name + ': ' + str(error)) from error
        require(stage.get('returncode') == 0 and stage.get('stop_reason') == 'EXIT', name + ' failed')
        print('Passed ' + name, flush=True)
        return stage

def clean_environment():
    # No inherited repository credentials, preload variables, Lean paths, or git/curl config.
    return {'PATH': '/usr/local/bin:/usr/bin:/bin', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC',
            'LEAN_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
            'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': '/dev/null',
            'GIT_TERMINAL_PROMPT': '0', 'GIT_ASKPASS': '/bin/false'}

def setup_tools(gate, work):
    c = gate.contract; tools_root = work / 'tooling'; tools_root.mkdir()
    env = clean_environment(); deadline = time.monotonic() + SETUP_SECONDS
    def run(name, args, cwd=tools_root):
        return gate.stage('setup_' + name, args, cwd, env, deadline - time.monotonic())
    pin = c['toolchain']; archive = tools_root / 'lean-4.19.0-linux.tar.zst'
    run('download_lean', ['curl', '--disable', '--fail', '--location', '--silent', '--show-error',
                         '--proto', '=https', '--proto-redir', '=https', '--connect-timeout', '30',
                         '--max-time', '600', '--output', str(archive), pin['archive_url']])
    require(archive.stat().st_size == pin['archive_bytes'] and sha(archive) == pin['archive_sha256'],
            'Official Lean release archive byte pin failed')
    run('extract_lean', ['tar', '--zstd', '--extract', '--file', str(archive), '--directory', str(tools_root), '--no-same-owner'])
    sysroot = tools_root / pin['distribution_dir']; lean = sysroot / 'bin/lean'; lake = sysroot / 'bin/lake'
    require(regular(lean) and sha(lean) == pin['lean_binary_sha256'], 'Lean binary pin mismatch')
    env.update(LEAN_SYSROOT=str(sysroot), PATH=str(sysroot / 'bin') + ':' + env['PATH'],
               LD_LIBRARY_PATH=str(sysroot / 'lib/lean') + ':' + str(sysroot / 'lib'), LEAN_PATH='')
    run('lean_version', [str(lean), '--version']); run('lake_version', [str(lake), '--version'])
    require((gate.output / 'setup_lean_version.log').read_text().strip() == pin['lean_version_text'], 'Lean version mismatch')
    require((gate.output / 'setup_lake_version.log').read_text().strip() == pin['lake_version_text'], 'Lake version mismatch')
    gate.receipt['toolchain'] = dict(pin, actual_lean_binary_sha256=sha(lean), actual_lake_binary_sha256=sha(lake)); gate.save()
    cp = c['checker']; checker_root = tools_root / 'checker'
    run('checker_init', ['git', 'init', '--quiet', str(checker_root)])
    git = ['git', '-c', 'credential.helper=', '-c', 'core.hooksPath=/dev/null', '-C', str(checker_root)]
    run('checker_fetch', git + ['fetch', '--no-tags', '--depth=1', cp['repository_url'], cp['source_commit']])
    run('checker_checkout', git + ['checkout', '--quiet', '--detach', 'FETCH_HEAD'])
    run('checker_commit', git + ['rev-parse', 'HEAD'])
    actual_commit = (gate.output / 'setup_checker_commit.log').read_text().strip()
    require(actual_commit == cp['source_commit'], 'Checker source commit mismatch')
    for row in cp['source_file_pins']:
        path = checker_root / safe_path(row['path'])
        require(regular(path) and path.stat().st_size == row['bytes'] and sha(path) == row['sha256'],
                'Checker source pin mismatch: ' + row['path'])
    require(read_json((checker_root / 'lake-manifest.json').read_bytes())['packages'] == [], 'Unexpected checker dependencies')
    require((checker_root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0', 'Checker toolchain mismatch')
    gate.receipt['checker_setup'] = {'status': 'PINNED_SOURCE_READY', 'actual_source_commit': actual_commit,
                                     'source_file_pins': cp['source_file_pins'], 'engineering_setup_only': True,
                                     'dependency_proofs_rebuilt': 0}; gate.save()
    # Lake 4.19 has no -j CLI option. One-CPU affinity and LEAN_NUM_THREADS=1 are inherited.
    run('checker_build', [str(lake)] + cp['build_args'], checker_root)
    run('checker_tracked_diff', git + ['diff', '--exit-code', 'HEAD', '--'])
    checker = checker_root / '.lake/build/bin/lean4checker'
    require(regular(checker), 'Checker executable was not produced')
    gate.receipt['checker_setup'].update(status='PASS_TOOL_BUILD', binary_sha256=sha(checker),
        binary_bytes=checker.stat().st_size, binary_equality_to_old_build_assumed=False,
        setup_wall_seconds=SETUP_SECONDS - (deadline - time.monotonic()))
    save_json(gate.output / 'tool-setup.json', {'toolchain': gate.receipt['toolchain'], 'checker': gate.receipt['checker_setup']})
    gate.save(); return lean, checker, env

def verify_restored(root, c, object_sha=None):
    expected, records = set(), []
    for row in c['accepted_imports']:
        record = {'module': row['module']}
        for kind in ['source', 'object']:
            path = root / row[kind + '_path']
            require(regular(path) and path.resolve() == path, 'Import is not a real regular file: ' + row[kind + '_path'])
            digest = sha(path)
            require(digest == row[kind + '_sha256'] and path.stat().st_size == row[kind + '_bytes'], 'Accepted import changed: ' + row['module'])
            record[kind + '_sha256'] = digest
        expected.add(row['object_path']); records.append(record)
    target = root / c['target_source_path']; obj = target.with_suffix('.olean')
    require(regular(target) and sha(target) == c['source_sha256'], 'Target source changed')
    if object_sha is None:
        require(not obj.exists(), 'Target object must not preexist fresh compilation')
    else:
        require(regular(obj) and sha(obj) == object_sha, 'Fresh object changed between stages')
        expected.add(str(obj.relative_to(root)))
    actual = {str(p.relative_to(root)) for p in (root / 'lean').rglob('*.olean')}
    require(actual == expected, 'Unexpected or missing object in the single Lean search root')
    return {'status': 'PASS_EXACT_INPUT_OBJECTS', 'imports': records, 'target_source_sha256': c['source_sha256'],
            'target_object_sha256': object_sha, 'sole_project_LEAN_PATH': str(root / 'lean'), 'regular_objects_only': True}

def audit_inventory(text, names, allowed):
    pattern = r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    matches = list(re.finditer(pattern, text))
    require([m.group(1) for m in matches] == names, 'Audit endpoint identity/order mismatch')
    result = []
    for match in matches:
        axioms = [n.strip() for n in (match.group(2) or '').split(',') if n.strip()]
        require(set(axioms) <= set(allowed), 'Unexpected axioms for ' + match.group(1))
        result.append({'theorem': match.group(1), 'axioms': axioms})
    return result

def proof_gate(gate, work, lean, checker, env):
    c = gate.contract; root = work / 'input'; lean_root = root / 'lean'
    target = root / c['target_source_path']; obj = target.with_suffix('.olean')
    env = dict(env, LEAN_PATH=str(lean_root))
    gate.receipt['proof_environment'] = {k: env[k] for k in ['LEAN_SYSROOT', 'LEAN_PATH', 'LEAN_NUM_THREADS']}
    save_json(gate.output / 'imports-before.json', verify_restored(root, c))
    (gate.output / 'OriginalThird.source.lean.txt').write_bytes(target.read_bytes())
    gate.receipt['phase'] = 'compile'; gate.save()
    gate.receipt['diagnostic_compile'] = {'profiler': True, 'profiler_threshold': 0, 'wall_limit_seconds': 90,
                                         'contract_stage_upper_bound_seconds': STAGE_SECONDS, 'source_unchanged': True}
    gate.save()
    gate.stage('compile', [str(lean), '--profile', '-Dprofiler.threshold=0', '-j1',
                          '-DElab.async=false', '-DwarningAsError=true', '-o',
                          str(obj.relative_to(lean_root)), str(target.relative_to(lean_root))],
               lean_root, env, seconds=90)
    require(regular(obj), 'No regular object after successful compilation')
    object_sha = sha(obj); gate.receipt.update(object_sha256=object_sha, object_bytes=obj.stat().st_size, phase='integrity')
    save_json(gate.output / 'imports-after-compile.json', verify_restored(root, c, object_sha))
    gate.receipt['phase'] = 'replay'; gate.save()
    gate.stage('replay', [str(checker), '--verbose', c['module']], lean_root, env)
    replayed = re.findall(r'^replaying (\S+)\s*$', (gate.output / 'replay.log').read_text(), flags=re.MULTILINE)
    require(replayed == [c['module']], 'Checker must report exactly the requested module')
    gate.receipt['phase'] = 'integrity'
    save_json(gate.output / 'imports-after-replay.json', verify_restored(root, c, object_sha))
    gate.receipt['same_object_replay'] = True
    audit = gate.output / 'OriginalThird.imported-audit.lean.txt'
    audit.write_text('import ' + c['module'] + '\n' + '\n'.join('#print axioms ' + n for n in c['endpoints']) + '\n')
    gate.receipt['phase'] = 'audit'; gate.save()
    gate.stage('audit', [str(lean), '-j1', '-DElab.async=false', '-DwarningAsError=true', str(audit)], lean_root, env)
    inventory = audit_inventory((gate.output / 'audit.log').read_text(), c['endpoints'], c['allowed_axioms'])
    gate.receipt['phase'] = 'integrity'
    save_json(gate.output / 'imports-after-audit.json', verify_restored(root, c, object_sha))
    gate.receipt['audit'] = {'status': 'PASS_EXACT_25_ENDPOINTS', 'inventory': inventory,
                             'source_sha256': sha(audit), 'allowed_axioms_only': True}
    gate.receipt.update(status='PASS_SCOPED', phase='complete'); gate.save()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--contract', type=Path, default=Path(__file__).with_name('gate_contract.json'))
    parser.add_argument('--input-archive', type=Path, required=True)
    parser.add_argument('--input-sha256', required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--work', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--validate-only', action='store_true'); mode.add_argument('--run-hosted', action='store_true')
    args = parser.parse_args()
    args.output, args.work, args.input_archive = args.output.resolve(), args.work.resolve(), args.input_archive.resolve()
    args.output.mkdir(parents=True, exist_ok=True); output = args.output / 'attempt001'; output.mkdir(exist_ok=False)
    raw = args.contract.read_bytes(); (output / 'gate_contract.json').write_bytes(raw)
    (output / 'gate_hosted_third.py.txt').write_bytes(Path(__file__).read_bytes())
    c = read_json(raw); check_contract(c)
    cpu = min(os.sched_getaffinity(0)); gate = Gate(output, c, cpu)
    gate.receipt.update(contract_sha256=hashlib.sha256(raw).hexdigest(), runner_sha256=sha(Path(__file__)),
        input_archive_sha256=args.input_sha256, mode='validate_only' if args.validate_only else 'hosted_gate',
        github={k: os.environ.get(k) for k in ['GITHUB_REPOSITORY', 'GITHUB_SHA', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT']})
    gate.save()
    def interrupted(signum, frame): raise InterruptedError('Received signal ' + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    try:
        if args.run_hosted:
            require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted',
                    'Proof execution requires an explicitly launched GitHub-hosted job')
            require(sys.platform == 'linux' and os.uname().machine == 'x86_64', 'Linux x86_64 required')
            os.sched_setaffinity(0, {cpu}); resource.setrlimit(resource.RLIMIT_AS, (AS_LIMIT, AS_LIMIT))
            args.work.mkdir(parents=True, exist_ok=False)
        validation = verify_bundle(args.input_archive, args.input_sha256, c, output, args.work / 'input' if args.run_hosted else None)
        gate.receipt['input_validation'] = {k: v for k, v in validation.items() if k != 'payload_files'}; gate.save()
        if args.validate_only:
            gate.receipt.update(status='PASS_INPUT_VALIDATION_ONLY', phase='complete', proof_processes_started=0)
        else:
            gate.receipt['phase'] = 'setup'; gate.save()
            lean, checker, env = setup_tools(gate, args.work)
            proof_gate(gate, args.work, lean, checker, env)
        return_code = 0
    except BaseException as exc:
        gate.receipt.update(status=gate.receipt['phase'].upper() + '_FAILED', failure_reason=str(exc))
        (output / 'failure-traceback.txt').write_text(traceback.format_exc()); return_code = 1
    finally:
        target = args.work / 'input' / c['target_source_path']; obj = target.with_suffix('.olean')
        if regular(target): (output / 'OriginalThird.source.lean.txt').write_bytes(target.read_bytes())
        if regular(obj):
            shutil.copyfile(obj, output / 'OriginalThird.olean')
            gate.receipt['retained_object'] = {'path': 'OriginalThird.olean', 'sha256': sha(obj), 'bytes': obj.stat().st_size,
                                               'accepted': gate.receipt['status'] == 'PASS_SCOPED'}
        gate.receipt['finished_at_utc'] = utc(); gate.save()
    print(json.dumps({'status': gate.receipt['status'], 'receipt': str(output / 'receipt.json'),
                      'canonical_gate': False, 'p196_decided': False}), flush=True)
    return return_code

if __name__ == '__main__':
    raise SystemExit(main())
