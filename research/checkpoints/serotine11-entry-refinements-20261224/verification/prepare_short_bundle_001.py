"""Freeze the requested bundle without starting any native process."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT.parents[2]
RECOVERY = Path('/workspace/scratch/4b38b451f007/p196_nonfull_b/dependency_recovery')
R1 = Path('/workspace/scratch/07e75ec900ea/p196/research/checkpoints/serotine1-nongrowth')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
SPECS = [
    ('EntryFrontier', '7c54408aa8e3ccc7b1c3e3e3405acb41c13b90797f26f10b6539ff3bac6bb7cc', 4),
    ('FourEntrySecond', 'bad6187fc2a2e37c391628ea082287211f3fa70a8d39bded09cdb92cd5e84fba', 2),
    ('FourEntryPrevious', 'e54474dbee98b018391c0ff02dadff5ec6a147f081a2a0b5292cde0ddc4fd18e', 4),
    ('IncomingFourSharpness', '3af8b584f7179c630973fd27ff8396ef43b9dfed7c80bf298efdcf7bd18c78a1', 1),
    ('IncomingFourControlReachability', 'a053bd633fa3e7e183fd421c52ffa6afeef900043c00f6a9ab121996c238f35d', 3),
]


def digest(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(chunk)
    return value.hexdigest()


def load(path):
    return json.loads(Path(path).read_text())


catalog = {}


def add(item, receipt):
    name = item['module']
    obj = item.get('object_sha256', item.get('olean_sha256'))
    source = item.get('source_sha256')
    if obj and source:
        catalog.setdefault(name, []).append({
            'source_sha256': source, 'object_sha256': obj,
            'acceptance_record': str(receipt),
            'acceptance_record_sha256': digest(receipt),
        })


gate5 = RECOVERY / 'Gate5-manifest.json'
gate5_identity = RECOVERY / 'Gate5-dependency_identity_receipt.json'
identity = {x['module']: x for x in load(gate5_identity)['coverage']}
for item in load(gate5)['modules']:
    assert item['computed_kernel_key'] == identity[item['module']]['accepted_kernel_key']
    add(item, gate5_identity)

a6 = RECOVERY / 'A6-manifest.json'
a6_ledger = load(RECOVERY / 'A6-original-kernel-replay-ok.json')
for item in load(a6)['modules']:
    if a6_ledger.get(item['module']) == item['computed_kernel_key']:
        add(item, a6)

for rel in ['checked-current-manifest.json', 'lastgrowth-dependency-recovery/manifest.json']:
    path = ROOT / 'verification' / rel
    doc = load(path)
    for item in doc.get('modules', doc.get('records', [])):
        add(item, path)

for item in load(R1 / 'verification_manifest.json')['modules']:
    add(item, R1 / 'verification_manifest.json')
triple = ROOT / 'verification/upstream-triple-public-acceptance.json'
add(load(triple), triple)
overflow_recovery = ROOT / 'verification/overflowentry-verification.json'
add(load(overflow_recovery)['accepted_dependency_recovery'], overflow_recovery)

r33_receipt = ROOT / 'verification/entryfrontier-r33-intake-001.json'
r33 = {}
for item in load(r33_receipt)['files']:
    row = r33.setdefault(item['module'], {'module': item['module']})
    key = 'object_sha256' if item['destination'].endswith('.olean') else 'source_sha256'
    row[key] = item['sha256_after']
for row in r33.values():
    add(row, r33_receipt)

search_roots = [ROOT, RECOVERY / 'gate5_verified/lean', REPO / 'lean', R1,
                ROOT / 'verification/lastgrowth-dependency-recovery/sources']
target_names = {'P196.Direct196Nongrowth.' + x[0] for x in SPECS}
target_hashes = {'P196.Direct196Nongrowth.' + x[0]: x[1] for x in SPECS}
seen = {}
stdlib = {'Init'}


def visit(name):
    if name in seen:
        return
    object_path = ROOT / (name.replace('.', '/') + '.olean')
    if name in target_names:
        source_hash = target_hashes[name]
        acceptance = None
        assert not object_path.exists(), f'Unscheduled existing target object: {object_path}'
    else:
        object_hash = digest(object_path)
        matches = [x for x in catalog.get(name, []) if x['object_sha256'] == object_hash]
        assert matches, f'No exact accepted source/object binding for {name}'
        acceptance = matches[0]
        source_hash = acceptance['source_sha256']
    candidates = [root / (name.replace('.', '/') + suffix)
                  for root in search_roots for suffix in ['.lean', '.lean.txt']]
    source_path = next((p for p in candidates if p.exists() and digest(p) == source_hash), None)
    assert source_path is not None, f'Exact source unavailable: {name}'
    content = source_path.read_text()
    imports = []
    for line in content.splitlines():
        if line.startswith('import '):
            imports.extend(line[7:].split('--', 1)[0].split())
    row = {
        'module': name, 'source_path': str(source_path), 'source_sha256': source_hash,
        'source_bytes': source_path.stat().st_size, 'imports': imports,
        'object_relative_path': name.replace('.', '/') + '.olean',
    }
    if acceptance:
        row.update(acceptance)
        row['object_path'] = str(object_path)
        row['object_bytes'] = object_path.stat().st_size
    seen[name] = row
    for child in imports:
        if child.startswith('P196.'):
            visit(child)
        else:
            stdlib.add(child)


for name, _, _ in SPECS:
    visit('P196.Direct196Nongrowth.' + name)

targets = []
endpoints = []
for name, _, expected_count in SPECS:
    module = 'P196.Direct196Nongrowth.' + name
    row = dict(seen[module])
    text = Path(row['source_path']).read_text()
    declared = re.findall(r'^theorem\s+([A-Za-z0-9_]+)', text, re.MULTILINE)
    printed = re.findall(r'^#print axioms\s+([A-Za-z0-9_]+)', text, re.MULTILINE)
    assert declared == printed and len(declared) == expected_count
    row['endpoints'] = ['Direct196Nongrowth.' + name + '.' + n for n in declared]
    endpoints.extend(row['endpoints'])
    targets.append(row)
assert len(endpoints) == 14

tools = {}
for key, path in [('lean', RUNTIME / 'toolchain/bin/lean'),
                  ('checker', RUNTIME / 'checker/.lake/build/bin/lean4checker')]:
    tools[key] = {'path': str(path), 'sha256': digest(path)}
standard_imports = []
for name in sorted(stdlib):
    path = RUNTIME / 'toolchain/lib/lean' / (name.replace('.', '/') + '.olean')
    standard_imports.append({'module': name, 'path': str(path), 'sha256': digest(path)})

audit_text = ''.join('import ' + x['module'] + '\n' for x in targets)
audit_text += '\n' + ''.join('#print axioms ' + x + '\n' for x in endpoints)
audit_path = ROOT / 'verification/short-bundle-001-imported-audit.lean.txt'
with audit_path.open('x') as stream:
    stream.write(audit_text)
manifest = {
    'schema': 'p196-fixed-short-native-bundle-v1',
    'status': 'PINNED_NOT_ALLOCATED_NOT_RUN',
    'prepared_at_utc': datetime.now(timezone.utc).isoformat(),
    'allocation_request': 'manager16-request956',
    'checkpoint_root': str(ROOT),
    'targets': targets,
    'endpoint_inventory': endpoints,
    'dependencies': [seen[n] for n in sorted(seen) if n not in target_names],
    'standard_imports': standard_imports,
    'toolchain': tools,
    'toolchain_version': 'leanprover/lean4:v4.19.0; compiler commit 6caaee842e94',
    'native_environment': {'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1'},
    'policy': {
        'address_space_limit_bytes': 2 * 1024 ** 3,
        'aggregate_native_wall_seconds': 60.0,
        'termination_reserve_seconds': 0.75,
        'warning_as_error': True,
        'stop_at_first_failure_or_timeout': True,
        'refuse_existing_attempt_directory': True,
        'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'native_sequence': 'compile and official same-object replay per target in listed order, then one full imported endpoint audit',
        'historical_dependency_rebuilds': False,
        'excluded_targets': ['IncomingFourFamily', 'IncomingFourPredecessorControl'],
    },
    'audit_source': {'path': str(audit_path), 'sha256': digest(audit_path)},
    'native_commands_run': [],
}
output = ROOT / 'verification/short-bundle-001-manifest.json'
with output.open('x') as stream:
    json.dump(manifest, stream, indent=2)
    stream.write('\n')
print(json.dumps({'manifest': str(output), 'sha256': digest(output),
                  'targets': len(targets), 'endpoints': len(endpoints),
                  'accepted_dependencies': len(manifest['dependencies'])}))
