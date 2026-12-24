"""Prepare only the third fixed native plan from already accepted exact bytes."""
from pathlib import Path
from datetime import datetime, timezone
import ast
import copy
import hashlib
import json
import os
import re
import uuid

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / 'verification'
PRIOR = V / 'short-bundle-002-manifest.json'
ACTUAL002 = V / 'hosted002-run51654967675/accepted-cache-intake.json'
R1 = V / 'r1-product-intake-001/resolved-five-pairs.json'
SOURCE_PREPARATION = V / 'short-bundle-003-source-preparation.json'
ENDPOINTS = V / 'short-bundle-003-endpoints.json'
RUNNER = V / 'run_short_bundle_003.py'
AUDIT = V / 'short-bundle-003-imported-audit.lean.txt'
PINS = {
    PRIOR: 'e81e17dc7e1c79363549fce7cfaa22edd48af9de6798e97b1c7e9c7c80d613d5',
    ACTUAL002: 'b2f87e55aa8e0f42c6247a010436251fe6d50dfb33cdf600f1f9dbb265fb695e',
    R1: '0ac9a040d601216360a240d230f2919fa09a157766e2cb32145793b8f2360dfc',
    SOURCE_PREPARATION: 'b3e0a29208291c9f16a98143cafd5910a06eb2d29498744ffc5d2a56d7279f9a',
    ENDPOINTS: '734400ba85c26246335122fbd3b8491ede2b413ef1640eb4898a1e8066d1fae5',
    RUNNER: 'a34db5b816a2d2e38faa7bd247ba155fe1a5b9341916b2a77afba1da7abce464',
    AUDIT: 'e0d7b4e1e9e44e01fe5889c7e4a3fd3a997cbe3864397c8d627c288c8fb7a054',
}
EXPECTED = ['P196.Direct196Nongrowth.' + n for n in [
    'FourEntryStrong', 'StrongEntryFrontier', 'IncomingFourPredecessorControl',
    'Original1000Mod11Control', 'Original1000PredecessorControl']]
NEEDED002 = {'P196.Direct196Nongrowth.' + n for n in [
    'EntryFrontier', 'FourEntrySecond', 'FourEntryPrevious']}


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise RuntimeError('Exact input hash mismatch: ' + str(path))


def load(path):
    return json.loads(Path(path).read_text())


def atomic_new(path, value):
    data = (json.dumps(value, indent=2) + '\n').encode()
    temporary = path.with_name(path.name + '.preparing-' + uuid.uuid4().hex + '.tmp')
    with temporary.open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.link(temporary, path)
    temporary.unlink()


def source_imports(path):
    result = []
    for line in Path(path).read_text().splitlines():
        if line.startswith('import '):
            result.extend(line[7:].split('--', 1)[0].split())
    return result


for path, expected in PINS.items():
    check(path, expected)
ast.parse(RUNNER.read_text(), filename=str(RUNNER))
prior, actual, r1 = load(PRIOR), load(ACTUAL002), load(R1)
assert actual['status'] == 'EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE'
assert actual['original_frozen_manifest_sha256'] == PINS[PRIOR]
assert actual['original_native_process_count'] == 11
assert actual['endpoint_count'] == 14 and actual['original_native_wall_seconds'] <= 60.0
assert actual['old_root_entryfrontier_overwritten'] is False
assert set(actual['imported_audit']['endpoint_axioms']) == set(prior['endpoint_inventory'])
allowed = set(prior['policy']['allowed_axioms'])
assert all(set(values) <= allowed for values in actual['imported_audit']['endpoint_axioms'].values())
assert actual['imported_audit']['exit_code'] == 0
assert r1['status'] == 'FIVE_ORIGINAL_ACCEPTED_PAIRS_RECOVERED_CLOSURE_COMPLETE'
assert not r1['missing_direct_dependencies'] and len(r1['accepted_pairs']) == 5
catalog = {x['module']: copy.deepcopy(x) for x in prior['dependencies']}
assert len(catalog) == 176
prior_targets = {x['module']: x for x in prior['targets']}
for row in actual['modules']:
    assert row['source_sha256'] == prior_targets[row['module']]['source_sha256']
    assert all(stage['exit_code'] == 0 for stage in row['stages'].values())
    if row['module'] not in NEEDED002:
        continue
    item = {k: copy.deepcopy(row[k]) for k in [
        'module', 'source_path', 'source_sha256', 'source_bytes', 'imports',
        'object_path', 'object_sha256', 'object_bytes']}
    item.update({
        'object_relative_path': item['module'].replace('.', '/') + '.olean',
        'acceptance_record': str(ACTUAL002), 'acceptance_record_sha256': PINS[ACTUAL002],
        'acceptance_mode': 'original hosted002 compile, same-object replay, and full imported audit',
        'original_run_id': actual['run_id'], 'original_source_commit': actual['source_commit'],
    })
    catalog[item['module']] = item
assert catalog['P196.Direct196Nongrowth.EntryFrontier']['source_sha256'] == '694f6f5b290ecf8ce69bc2e14895f0ee09c52c6e857306e667258732e40f75b2'
for row in r1['accepted_pairs']:
    assert row['original_report_acceptance'] is True
    assert row['status'] == 'EXACT_ORIGINAL_ACCEPTED_PAIR_REUSED'
    stem = row['module'].replace('.', '/')
    source = Path(r1['accepted_cache']) / (stem + '.lean')
    obj = Path(r1['accepted_cache']) / (stem + '.olean')
    trace = Path(r1['accepted_cache']) / (stem + '.trace')
    check(trace, row['trace_sha256'])
    item = {k: copy.deepcopy(row[k]) for k in [
        'module', 'source_sha256', 'object_sha256', 'imports', 'original_replay_key', 'trace_sha256']}
    item.update({
        'source_path': str(source), 'source_bytes': source.stat().st_size,
        'object_path': str(obj), 'object_bytes': obj.stat().st_size,
        'object_relative_path': stem + '.olean',
        'acceptance_record': str(R1), 'acceptance_record_sha256': PINS[R1],
        'acceptance_mode': 'exact original accepted pair with complete resolved dependency closure',
    })
    assert item['module'] not in catalog
    catalog[item['module']] = item
assert len(catalog) == 184
for row in catalog.values():
    check(row['source_path'], row['source_sha256'])
    check(row['object_path'], row['object_sha256'])
    check(row['acceptance_record'], row['acceptance_record_sha256'])
    assert source_imports(row['source_path']) == row['imports'], row['module']

sources = load(SOURCE_PREPARATION)
targets, endpoints = [], []
assert [x['module'] for x in sources['targets']] == EXPECTED
for row in sources['targets']:
    check(row['source_path'], row['source_sha256'])
    text = Path(row['source_path']).read_text()
    names = re.findall(r'^theorem\s+([A-Za-z0-9_]+)', text, re.MULTILINE)
    assert names == re.findall(r'^#print axioms\s+([A-Za-z0-9_]+)', text, re.MULTILINE)
    assert len(names) == row['endpoint_count']
    stem = row['module'].replace('.', '/')
    assert not (ROOT / (stem + '.olean')).exists(), 'Unscheduled target object exists'
    item = {k: copy.deepcopy(row[k]) for k in ['module', 'source_path', 'source_sha256', 'source_bytes']}
    item.update({
        'imports': source_imports(row['source_path']), 'object_relative_path': stem + '.olean',
        'endpoints': ['Direct196Nongrowth.' + row['module'].split('.')[-1] + '.' + name for name in names],
        'verification_status': 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED',
    })
    endpoints.extend(item['endpoints'])
    targets.append(item)
assert len(endpoints) == len(set(endpoints)) == 28
assert endpoints == load(ENDPOINTS)['endpoints']
standard = {x['module']: x for x in prior['standard_imports']}
known = set(catalog) | set(EXPECTED) | set(standard)
positions = {name: i for i, name in enumerate(EXPECTED)}
for row in list(catalog.values()) + targets:
    for imported in row['imports']:
        assert imported in known, (row['module'], imported)
        if imported in positions:
            assert row['module'] in positions and positions[imported] < positions[row['module']]
seen = set()
def walk(name):
    if name in seen or name in standard:
        return
    seen.add(name)
    row = catalog[name] if name in catalog else targets[positions[name]]
    for imported in row['imports']:
        walk(imported)
for name in EXPECTED:
    walk(name)
assert seen == set(catalog) | set(EXPECTED)
for item in prior['toolchain'].values():
    check(item['path'], item['sha256'])
for item in standard.values():
    check(item['path'], item['sha256'])
policy = copy.deepcopy(prior['policy'])
policy['excluded_targets'] = ['IncomingFourFamily']
manifest = {
    'schema': 'p196-fixed-short-native-bundle-v3',
    'status': 'PINNED_NOT_ALLOCATED_NOT_RUN',
    'target_verification_status': 'ALL_FIVE_NEW_TARGETS_NOT_YET_COMPILED',
    'prepared_at_utc': datetime.now(timezone.utc).isoformat(),
    'allocation_request': None, 'checkpoint_root': str(ROOT),
    'targets': targets, 'endpoint_inventory': endpoints,
    'dependencies': [catalog[name] for name in sorted(catalog)],
    'standard_imports': copy.deepcopy(prior['standard_imports']),
    'toolchain': copy.deepcopy(prior['toolchain']),
    'toolchain_version': prior['toolchain_version'],
    'native_environment': {'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1'},
    'project_namespaces': ['P196.', 'P196Research13.'], 'unbound_imports_permitted': False,
    'policy': policy,
    'audit_source': {'path': str(AUDIT), 'sha256': PINS[AUDIT]},
    'accepted_dependency_provenance': {
        'prior176': {'manifest_path': str(PRIOR), 'sha256': PINS[PRIOR]},
        'actual002': {'intake_path': str(ACTUAL002), 'sha256': PINS[ACTUAL002],
            'run_id': actual['run_id'], 'source_commit': actual['source_commit'],
            'imported_module_count': 3, 'original_full_gate_endpoint_count': 14},
        'resolved_r1_five': {'intake_path': str(R1), 'sha256': PINS[R1], 'module_count': 5},
    },
    'prepared_source_snapshot_record': {'path': str(SOURCE_PREPARATION), 'sha256': PINS[SOURCE_PREPARATION]},
    'native_commands_run': [],
}
for path, expected in PINS.items():
    check(path, expected)
output = V / 'short-bundle-003-manifest.json'
atomic_new(output, manifest)
print(json.dumps({'manifest': str(output), 'sha256': digest(output),
    'targets': 5, 'endpoints': 28, 'accepted_dependencies': len(catalog), 'native_commands_run': []}))
