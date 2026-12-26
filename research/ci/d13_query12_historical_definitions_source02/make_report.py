#!/usr/bin/env python3
"""Preserve one lane's actual records; no proof execution."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys

def stage_exact_caller_transport(repo, out, report, lane, expected_sha):
    text_limit, chunk_limit = 8 * 1024**2, 1024 * 1024
    expected_binding_sha = os.environ['P196_CALLER_TRANSPORT_SHA256']
    assert re.fullmatch(r'[0-9a-f]{64}', expected_binding_sha)
    source_root = repo / 'research/ci/d13_query12_historical_definitions_source02/caller-transport' / lane
    assert source_root.is_dir() and not source_root.is_symlink()
    def read_exact(path, expected, size, cap):
        assert path.is_file() and not path.is_symlink()
        assert type(size) is int and 0 < size <= cap
        assert re.fullmatch(r'[0-9a-f]{64}', expected)
        assert path.stat().st_size == size
        with path.open('rb') as stream:
            raw = stream.read(cap + 1)
        assert len(raw) == size and hashlib.sha256(raw).hexdigest() == expected
        return raw
    binding_path = source_root / 'BINDING.json'
    assert binding_path.is_file() and not binding_path.is_symlink()
    binding_raw = read_exact(binding_path, expected_binding_sha, binding_path.stat().st_size, text_limit)
    binding = json.loads(binding_raw.decode('utf-8'))
    assert isinstance(binding, dict) and set(binding) == {
        'schema', 'manifest_path', 'manifest_sha256', 'manifest_bytes',
        'caller_sha256', 'caller_bytes', 'chunk_bytes', 'chunk_count'}
    assert binding['schema'] == 'p196.exact-caller-transport-binding.v1'
    assert binding['caller_sha256'] == expected_sha
    assert type(binding['caller_bytes']) is int and binding['caller_bytes'] > text_limit
    assert binding['manifest_path'] == 'source_pins.chunks/MANIFEST.json'
    assert binding['chunk_bytes'] == chunk_limit and type(binding['chunk_count']) is int
    assert (binding['caller_bytes'] + chunk_limit - 1) // chunk_limit <= binding['chunk_count']
    assert binding['chunk_count'] <= (binding['caller_bytes'] + chunk_limit - 4) // (chunk_limit - 3)
    manifest_raw = read_exact(source_root / 'MANIFEST.json',
                              binding['manifest_sha256'], binding['manifest_bytes'], text_limit)
    manifest = json.loads(manifest_raw.decode('utf-8'))
    assert isinstance(manifest, dict) and set(manifest) == {
        'schema', 'original_name', 'encoding', 'sha256', 'bytes', 'chunks'}
    assert manifest['schema'] == 'p196.exact-caller-text-chunks.v1'
    assert manifest['original_name'] == 'source_pins.json' and manifest['encoding'] == 'utf8-concatenation'
    assert manifest['sha256'] == expected_sha and manifest['bytes'] == binding['caller_bytes']
    assert isinstance(manifest['chunks'], list) and len(manifest['chunks']) == binding['chunk_count']
    destinations = [out / 'source_pins.chunks', report / 'source_pins.chunks']
    for directory in destinations:
        assert not directory.exists() and not directory.is_symlink()
        directory.mkdir()
    def preserve(name, raw):
        for directory in destinations:
            with (directory / name).open('xb') as stream:
                stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    preserve('BINDING.json', binding_raw)
    preserve('MANIFEST.json', manifest_raw)
    digest, size = hashlib.sha256(), 0
    for index, chunk in enumerate(manifest['chunks']):
        name = 'part-' + str(index).zfill(3) + '.raw'
        assert isinstance(chunk, dict) and set(chunk) == {'path', 'offset', 'sha256', 'bytes'}
        assert chunk['path'] == 'source_pins.chunks/' + name and chunk['offset'] == size
        assert type(chunk['bytes']) is int and 0 < chunk['bytes'] <= chunk_limit
        assert index == binding['chunk_count'] - 1 or chunk_limit - 3 <= chunk['bytes']
        raw = read_exact(source_root / name, chunk['sha256'], chunk['bytes'], chunk_limit)
        raw.decode('utf-8')
        preserve(name, raw)
        digest.update(raw); size += len(raw)
        assert size <= binding['caller_bytes']
    assert size == binding['caller_bytes'] and digest.hexdigest() == expected_sha
    return {'schema': 'p196.exact-caller-report-transport.v1',
            'original_name': 'source_pins.json', 'sha256': expected_sha, 'bytes': size,
            'binding_sha256': expected_binding_sha, 'binding_bytes': len(binding_raw),
            'manifest_sha256': binding['manifest_sha256'], 'manifest_bytes': len(manifest_raw),
            'encoding': 'utf8-concatenation', 'chunks': manifest['chunks'],
            'original_native_caller_unchanged': True, 'generic_text_limit_bytes': text_limit}

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
repo = Path.cwd().resolve(); lane = os.environ['P196_LANE']
assert lane in ('definitions',)
out = Path(os.environ['RUNNER_TEMP']) / ('d13-query12-historical-definitions-source02-' + lane)
key = os.environ['GITHUB_RUN_ID'] + '_' + os.environ['GITHUB_RUN_ATTEMPT'] + '_' + lane
relative = 'reports/research/Query12HistoricalDefinitionsSource02/' + key
report = repo / relative; assert not report.exists(); report.mkdir(parents=True)
master_file = out / 'strict-object-verification.json'
master = json.loads(master_file.read_text()) if master_file.exists() else {'status': 'gate_not_started', 'targets': {}, 'completed_targets': []}
pins_file = repo / 'research/ci/d13_query12_historical_definitions_source02' / ('source_pins_' + lane + '.json')
assert sha(pins_file) == os.environ['PINS_SHA256']
pins = json.loads(pins_file.read_text()); completed = master.get('completed_targets', [])
assert completed == pins['target_order'][:len(completed)]
assert all(master['targets'][n]['status'] == 'passed' for n in completed)
if master['status'] == 'passed':
    assert completed == pins['target_order'] and master['strict_objects_and_replayed_objects_identical']
caller_transport = stage_exact_caller_transport(repo, out, report, lane, os.environ['PINS_SHA256'])
names = ['strict-object-verification.json', 'preflight.json', 'accepted148-recovery.json', 'accepted188-recovery.json', 'accepted241-recovery.json', 'accepted245-recovery.json', 'accepted246-recovery.json', 'accepted248-recovery.json', 'accepted261-recovery.json', 'accepted278-recovery.json', 'accepted279-recovery.json', 'accepted296-recovery.json', 'accepted534-recovery.json', 'accepted538-recovery.json', 'accepted541-recovery.json', 'accepted545-recovery.json', 'accepted634-recovery.json', 'accepted720-recovery.json', 'accepted730-recovery.json', 'accepted732-recovery.json', 'legacy-five-recovery.json', 'EXECUTION_GUARD.json', 'RUNNING_INTENT.json', 'driver.log']
for i in range(len(pins['target_order'])):
    names += ['target-' + str(i) + '.json', 'AuditTarget' + str(i) + '.lean']
    for stem in ('strict-build-', 'official-same-object-replay-', 'audit-imported-endpoints-'):
        names += [stem + str(i) + '.json', stem + str(i) + '.log']
for name in names:
    p = out / name
    if p.is_file():
        assert not p.is_symlink(); shutil.copyfile(p, report / name)
manifest = {'status': master['status'], 'source_commit': os.environ['GITHUB_SHA'],
            'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
            'lane': lane, 'completed_targets': completed,
            'sha256': {p.relative_to(report).as_posix(): sha(p) for p in report.rglob('*') if p.is_file()},
            'source_pins_transport': caller_transport,
            'scope': pins['scope'], 'other_lane_acceptance_inferred': False}
(report / 'receipt_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
helper = repo / pins['current_publication_helper']['path']
assert sha(helper) == pins['current_publication_helper']['sha256'] == '93b425394ca1681a040c471a1ac551a7f33a75484d70ee9a8c65e4078b4aa9ca'
assert pins['publication_helper']['sha256'] == 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
log = report / 'publication-helper.log'
if master_file.exists() and all(k in master for k in ('manifest_sha256', 'compiler_sha256', 'checker_sha256', 'checker_commit')):
    args = [sys.executable, str(helper), '--gate-output', str(out), '--repo-root', str(repo),
            '--report-dir', relative + '/accepted-objects', '--pins-sha256',
            os.environ['PINS_SHA256'], '--source-commit', os.environ['GITHUB_SHA'],
            '--caller-transport-sha256', os.environ['P196_CALLER_TRANSPORT_SHA256']]
    for name in pins['target_order']: args += ['--target', name]
    with log.open('w') as f:
        result = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT)
    code = result.returncode
else:
    log.write_text('No complete verification input exists; no object publication attempted.\n')
    code = 0
(report / 'publication-helper-status.json').write_text(json.dumps({
    'exit_code': code, 'log_sha256': sha(log), 'helper_sha256': sha(helper),
    'proof_execution': False, 'scope': 'Only explicit passed targets can be published.'
}, indent=2) + '\n')
portable = out / 'portable_report' / key
assert not portable.exists()
portable.parent.mkdir(parents=True, exist_ok=True)
shutil.copytree(report, portable)
print(json.dumps({'report': relative, 'status': master['status'], 'completed_targets': completed,
                  'publication_exit_code': code}), flush=True)
sys.exit(code)
