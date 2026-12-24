"""Standalone target compilation/replay over previously verified objects.

This deliberately does not claim a canonical whole-closure verification.
It never runs Lake on a mathematical module and never creates Lake traces.
"""
from pathlib import Path, PurePosixPath
import argparse
import datetime
import hashlib
import io
import json
import os
import re
import resource
import subprocess
import sys
import tarfile
import time

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(p):
    return json.loads(p.read_text())

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

parser = argparse.ArgumentParser()
parser.add_argument('manifest', type=Path)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--repository', type=Path, default=Path.cwd())
parser.add_argument('--validate-only', action='store_true')
args = parser.parse_args()
ROOT = args.repository.resolve()
MANIFEST = args.manifest.resolve()
CONFIG = read(MANIFEST)
OUT = args.output.resolve()
OUT.mkdir(parents=True, exist_ok=True)
REPORT = {'schema': 'p196.standalone_target_gate.v1', 'status': 'incomplete',
    'method': 'standalone_source_object_bound_target_compile_and_official_kernel_replay',
    'started_at_utc': now(), 'source_commit': os.environ.get('GITHUB_SHA'),
    'run_id': os.environ.get('GITHUB_RUN_ID'), 'job_id_note': 'See original workflow job metadata.',
    'input_manifest_sha256': sha(MANIFEST), 'requested_modules': CONFIG['pending_modules'],
    'runner_sha256': sha(Path(__file__)),
    'dependency_rebuilds': sum(bool(x.get('recovery_of_previously_verified_object')) for x in CONFIG['modules'].values()),
    'protected_baseline_dependency_rebuilds': 0, 'invented_lake_traces': 0,
    'canonical_whole_closure_gate': False, 'steps': [], 'targets': {}, 'errors': []}

def save():
    REPORT['updated_at_utc'] = now()
    (OUT / 'TARGET_GATE_REPORT.json').write_text(json.dumps(REPORT, indent=2) + '\n')

save()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

try:
    assert CONFIG['scope'] == 'standalone_pending_target_gate'
    assert CONFIG['canonical_verifier_changed'] is False
    assert CONFIG['invented_lake_traces'] == 0
    assert sha(Path(__file__)) == CONFIG['runner_sha256']
    for path, expected in CONFIG['protected_git_blobs'].items():
        actual = subprocess.check_output(['git', 'hash-object', path], cwd=ROOT, text=True).strip()
        assert actual == expected, (path, 'protected input')
    for path, expected in CONFIG['protected_source_pins'].items():
        assert sha(ROOT / path) == expected, (path, 'protected finite source')
    if os.environ.get('GITHUB_REF_NAME'):
        assert os.environ['GITHUB_REF_NAME'] == CONFIG['branch']
    parts = []
    for row in CONFIG['archive_parts']:
        p = ROOT / row['path']
        assert sha(p) == row['sha256'] and p.stat().st_size == row['bytes'], row['path']
        parts.append(p.read_bytes())
    data = b''.join(parts)
    assert hashlib.sha256(data).hexdigest() == CONFIG['archive_sha256']
    assert len(data) == CONFIG['archive_bytes']
    archive_path = OUT / 'input-overlay.tar.gz'
    archive_path.write_bytes(data)
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as archive:
        for member in archive.getmembers():
            path = PurePosixPath(member.name)
            assert not path.is_absolute() and '..' not in path.parts
            assert member.isfile(), member.name
            assert member.name in CONFIG['archive_files'], member.name
            contents = archive.extractfile(member).read()
            assert hashlib.sha256(contents).hexdigest() == CONFIG['archive_files'][member.name]
            dest = OUT / member.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(contents)
        assert {m.name for m in archive.getmembers()} == set(CONFIG['archive_files'])
    del data, parts
    OVERLAY = OUT / 'overlay'
    assert ROOT == Path(os.environ['GITHUB_WORKSPACE']).resolve()
    assert OUT == Path(os.environ['RUNNER_TEMP']).resolve() / 'aaec-spatial-target-evidence'
    cache_entries = CONFIG['accepted_cache_intakes']
    assert len(cache_entries) == 1
    cache_modules = set(cache_entries[0]['modules'])
    assert cache_modules == {'P196.UniformCapGluing.RightInteriorCoherence'}
    assert not cache_modules.intersection(CONFIG['pending_modules'])
    assert not cache_modules.intersection(x['module'] for x in CONFIG['added_sources'])
    intake_helper = ROOT / 'reports/research/AAECSpatialCoherenceGate/intake_checked_cache.py'
    assert sha(intake_helper) == CONFIG['cache_intake_sha256']
    subprocess.run([sys.executable, str(intake_helper), '--cache-index', '0'],
                   cwd=ROOT, check=True, preexec_fn=limits, timeout=1200)
    intake_path = OUT / 'CACHE_INTAKE_0.json'
    intake_receipt = read(intake_path)
    assert intake_receipt['passed'] is True
    assert {x['module'] for x in intake_receipt['copied']} == cache_modules
    assert intake_receipt['recompiled_or_replayed'] == []
    REPORT['accepted_cache_intakes'] = [{'receipt': str(intake_path.relative_to(OUT)),
        'receipt_sha256': sha(intake_path), 'details': intake_receipt}]
    for added in CONFIG['added_sources']:
        module = added['module']
        assert module == 'InteriorEncodingReflection' or re.fullmatch(r'P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+', module)
        relative = PurePosixPath(added['path'])
        assert not relative.is_absolute() and '..' not in relative.parts
        source_path = ROOT / relative
        assert sha(source_path) == added['source_sha256']
        target = OVERLAY / (module.replace('.', '/') + '.lean')
        assert not target.exists(), (module, 'would overwrite baseline source')
        assert not target.with_suffix('.olean').exists(), (module, 'unexpected target object')
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source_path.read_bytes())
    assert {x['module'] for x in CONFIG['added_sources']} == set(CONFIG['pending_modules'])
    assert cache_modules | set(CONFIG['pending_modules']) == set(CONFIG['non_archive_modules'])
    assert set(CONFIG['modules']) - set(CONFIG['protected_baseline_modules']) == set(CONFIG['non_archive_modules'])
    sys.path.insert(0, str(ROOT / 'tools'))
    from lean_source import banned_matches, imports as source_imports, meta_matches, strip
    modules = CONFIG['modules']
    pending = CONFIG['pending_modules']
    assert len(pending) == len(set(pending))
    ready = set(modules) - set(pending)
    for module, row in modules.items():
        src = OVERLAY / (module.replace('.', '/') + '.lean')
        assert sha(src) == row['source_sha256'], module
        text = src.read_text()
        assert source_imports(text) == row['imports'], module
        assert not list(banned_matches(strip(text))), module
        assert not list(meta_matches(strip(text))), module
        imports = [m for m in row['imports'] if m.startswith('P196.') or m == 'InteriorEncodingReflection']
        assert all(m in modules for m in imports), (module, imports)
        obj = src.with_suffix('.olean')
        if module in ready:
            assert row['status'] == 'previously_verified'
            assert sha(obj) == row['olean_sha256'], module
        else:
            assert row['status'] == 'pending_target'
            assert not obj.exists(), module
    known = set(ready)
    for module in pending:
        assert all(x in known for x in modules[module]['imports'] if x.startswith('P196.') or x == 'InteriorEncodingReflection')
        known.add(module)
    assert known == set(modules)
    REPORT['validated_input_files'] = len(CONFIG['archive_files']) + len(CONFIG['added_sources']) + 2 * len(cache_modules)
    REPORT['validated_previous_dependency_objects'] = len(ready)
    REPORT['validated_pending_targets'] = len(pending)
    REPORT['rules'] = 'passed_using_unchanged_canonical_lean_source_functions'
    save()
    if args.validate_only:
        REPORT['status'] = 'input_validation_only_no_compilation_or_replay'
        save()
        print(json.dumps({'status': REPORT['status'], 'dependencies': len(ready), 'pending': pending}))
        raise SystemExit(0)

    version = subprocess.check_output(['lean', '--version'], cwd=ROOT / 'lean', text=True).strip()
    assert 'version 4.19.0,' in version, version
    sysroot = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT / 'lean', text=True).strip()
    checker_root = ROOT / 'lean/.lake/lean4checker'
    checker_head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checker_root, text=True).strip()
    assert checker_head == CONFIG['official_checker_commit']
    assert subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=checker_root, text=True).strip() == ''
    checker = checker_root / '.lake/build/bin/lean4checker'
    assert checker.is_file()
    env = dict(os.environ, LEAN_PATH=str(OVERLAY), LEAN_SYSROOT=sysroot, LEAN_NUM_THREADS='1')
    REPORT['compiler_version'] = version
    REPORT['compiler_binary_sha256'] = sha(Path(sysroot) / 'bin' / 'lean')
    assert REPORT['compiler_binary_sha256'] == CONFIG['expected_compiler_binary_sha256'], ('compiler binary pin', REPORT['compiler_binary_sha256'])
    REPORT['toolchain'] = CONFIG['toolchain']
    REPORT['official_checker_commit'] = checker_head
    REPORT['official_checker_binary_sha256'] = sha(checker)
    assert REPORT['official_checker_binary_sha256'] == CONFIG['expected_checker_binary_sha256'], ('checker binary pin', REPORT['official_checker_binary_sha256'])
    REPORT['official_checker_source'] = 'https://github.com/leanprover/lean4checker/tree/' + checker_head
    REPORT['requested_exact_cache_key'] = CONFIG['restore_cache_key']
    smoke = subprocess.run([str(checker), 'Init.Prelude'], cwd=OVERLAY, env=env,
                           capture_output=True, text=True, preexec_fn=limits, timeout=1200)
    (OUT / 'checker_smoke.log').write_text(smoke.stdout + smoke.stderr)
    assert smoke.returncode == 0, 'Official checker smoke test failed'
    save()
    for module in pending:
        row = modules[module]
        src = OVERLAY / (module.replace('.', '/') + '.lean')
        rec = {'module': module, 'source_sha256': sha(src), 'source_unchanged': True,
            'source_commit': REPORT['source_commit'], 'run_id': REPORT['run_id'],
            'scope': 'standalone_target_only', 'steps': [], 'passed': False,
            'recovery_of_previously_verified_object': bool(row.get('recovery_of_previously_verified_object')),
            'prior_accepted_object_sha256': row.get('prior_object_sha256'),
            'dependency_source_object_hashes': {}, 'official_checker_commit': checker_head,
            'official_checker_binary_sha256': REPORT['official_checker_binary_sha256']}
        for dep in row['imports']:
            if dep.startswith('P196.') or dep == 'InteriorEncodingReflection':
                base = OVERLAY / dep.replace('.', '/')
                rec['dependency_source_object_hashes'][dep] = {
                    'source_sha256': sha(base.with_suffix('.lean')),
                    'olean_sha256': sha(base.with_suffix('.olean'))}
        stem = OUT / 'verification' / (module.replace('.', '_') + '.ci_' + str(REPORT['run_id']))
        stem.parent.mkdir(parents=True, exist_ok=True)
        Path(str(stem) + '.source.lean').write_bytes(src.read_bytes())
        commands = [('compile', ['lean', '-j1', '-DwarningAsError=true', '-o', str(src.with_suffix('.olean')), str(src)]),
                    ('kernel_replay', [str(checker), module])]
        for stage, command in commands:
            log = Path(str(stem) + '.' + stage + '.log')
            start = time.monotonic()
            try:
                with log.open('w') as stream:
                    result = subprocess.run(command, cwd=OVERLAY, env=env, stdout=stream,
                        stderr=subprocess.STDOUT, preexec_fn=limits, timeout=1200)
                code = result.returncode
            except subprocess.TimeoutExpired:
                code = 'WALL_TIMEOUT_1200'
            step = {'step': stage, 'exit': code, 'native_returncode': code if isinstance(code, int) else None,
                'seconds': time.monotonic()-start,
                'cumulative_child_maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                'log': str(log.relative_to(OUT)), 'log_sha256': sha(log)}
            rec['steps'].append(step)
            rec['source_unchanged'] = sha(src) == rec['source_sha256']
            if code == 0:
                assert src.with_suffix('.olean').is_file(), (module, 'successful stage has no object')
            if src.with_suffix('.olean').exists():
                object_hash = sha(src.with_suffix('.olean'))
                if stage == 'compile':
                    rec['olean_sha256'] = object_hash
                    rec['compiled_olean_sha256'] = object_hash
                    if row.get('recovery_of_previously_verified_object'):
                        rec['recovered_object_matches_prior'] = object_hash == row['prior_object_sha256']
                        rec['object_provenance'] = ('fresh_recovery_compile_exact_prior_bytes' if rec['recovered_object_matches_prior']
                                                    else 'fresh_recovery_compile_distinct_bytes_requires_replay')
                else:
                    rec['post_replay_olean_sha256'] = object_hash
                    assert object_hash == rec['compiled_olean_sha256'], (module, 'object changed during replay')
            REPORT['targets'][module] = rec
            Path(str(stem)+'.json').write_text(json.dumps(rec, indent=2)+'\n')
            save()
            print(json.dumps({'module': module, **step}), flush=True)
            assert rec['source_unchanged'], module
            if code != 0:
                print(log.read_text()[-22000:], flush=True)
                raise RuntimeError(module + ' ' + stage + ' failed: ' + str(code))
        text = Path(str(stem)+'.compile.log').read_text()
        axioms = {name: [x.strip() for x in names.split(',') if x.strip()]
            for name, names in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text)}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
            axioms[name] = []
        assert set(axioms) == set(row['expected_endpoints']), (module, axioms)
        assert all(set(names) <= {'propext', 'Classical.choice', 'Quot.sound'} for names in axioms.values())
        for dep, pins in rec['dependency_source_object_hashes'].items():
            base = OVERLAY / dep.replace('.', '/')
            assert sha(base.with_suffix('.lean')) == pins['source_sha256']
            assert sha(base.with_suffix('.olean')) == pins['olean_sha256']
        rec['axioms'] = axioms
        rec['passed'] = True
        REPORT['targets'][module] = rec
        Path(str(stem)+'.json').write_text(json.dumps(rec, indent=2)+'\n')
        save()
    for module in modules:
        row = modules[module]
        base = OVERLAY / module.replace('.', '/')
        assert sha(base.with_suffix('.lean')) == row['source_sha256']
        expected_object = row['olean_sha256'] if module in ready else REPORT['targets'][module]['compiled_olean_sha256']
        assert sha(base.with_suffix('.olean')) == expected_object
    REPORT['status'] = 'passed'
    REPORT['fresh_target_compiles'] = len(pending)
    REPORT['accepted_object_recovery_modules'] = [m for m in pending if modules[m].get('recovery_of_previously_verified_object')]
    REPORT['new_research_target_modules'] = [m for m in pending if not modules[m].get('recovery_of_previously_verified_object')]
    REPORT['fresh_target_official_replays'] = len(pending)
    REPORT['target_endpoints_audited'] = sum(len(modules[m]['expected_endpoints']) for m in pending)
    REPORT['previous_dependencies_unchanged'] = True
    REPORT['P196_decided'] = False
    save()
except Exception as error:
    REPORT['status'] = 'failed'
    REPORT['errors'].append(repr(error))
    save()
    raise
