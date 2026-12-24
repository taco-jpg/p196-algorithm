from pathlib import Path
import ast
import hashlib
import json
import os
import re
import shutil
import stat

ROOT = Path(__file__).resolve().parent
CONTROL = ROOT / 'native13_controls'
PLAN_SHA = 'e020bf3d28752a568d966e0d457bc9eefe008098402e69874f4b34db56e8bbeb'
GATE_SHA = '0c8b831eabf3720f21889c425248a77194d8625279c632d4b90c511f49947679'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

assert sha(CONTROL / 'native_plan.json') == PLAN_SHA
assert sha(CONTROL / 'native_gate.py') == GATE_SHA
plan = read(CONTROL / 'native_plan.json')
old = read(ROOT / 'native12_controls/native_plan.json')
master = read(ROOT / 'native12_attempt01/strict-object-verification.json')
assert len(master['completed_targets']) == 9
assert len(plan['modules']) == 248 and len(plan['targets']) == 38
assert len(set(plan['target_order'])) == 38
assert set(plan['targets']) == set(plan['target_order'])
assert set(plan['modules']).isdisjoint(plan['targets'])
assert plan['native_prefix_chain'][:10] == old['native_prefix_chain']
assert plan['width7_accepted_prefix'] == old['width7_accepted_prefix']
assert plan['audit_completion_accepted_prefix'] == old['audit_completion_accepted_prefix']
assert set(old['modules']) | set(master['completed_targets']) | {'P196.NeutralNineCap.Moving'} == set(plan['modules'])
assert plan['limits'] == old['limits'] == {'cpu_seconds': 1200, 'wall_seconds': 1210, 'address_space_bytes': 8589934592, 'cpu_count': 1, 'lean_threads': 1}
assert plan['min_free_output_bytes'] == 64 * 1024**2
assert plan['input_materialization_mode'] == 'HASH_VERIFIED_READONLY_HARDLINKS'
assert not (ROOT / 'native13_attempt01').exists()
assert not (ROOT / 'native13_invocation.json').exists()
assert len(plan['historical_moving_accepted_prefix']) == 1
assert len(plan['audit_completion_accepted_prefix']) == 1
assert len(plan['native_accepted_prefix']) == 43
assert len(plan['width7_accepted_prefix']) == 3
assert len(plan['base_modules']) == 116 and len(plan['accepted_prefix']) == 84

for key, filename in [('controller_sha256','native_gate.py'), ('utility_sha256','utility.py'),
        ('restorer_sha256','restore84.py'), ('native_prefix_helper_sha256','native_prefix_evidence.py'),
        ('width7_supplement_helper_sha256','width7_supplement.py'),
        ('audit_completion_supplement_helper_sha256','audit_completion_supplement.py'),
        ('historical_moving_supplement_helper_sha256','historical_moving_supplement.py')]:
    assert sha(CONTROL / filename) == plan[key]
    ast.parse((CONTROL / filename).read_text())
for role in ['compiler', 'checker']:
    assert sha(plan[role + '_path']) == plan[role + '_sha256']
for item in plan['native_prefix_chain'] + [plan['artifact'], plan['width7_supplement'],
        plan['audit_completion_supplement'], plan['historical_moving_supplement']]:
    assert sha(item['path']) == item['sha256']

files = []
for name, binding in plan['modules'].items():
    base = Path(plan['historical_moving_input_reuse_root'] if name == 'P196.NeutralNineCap.Moving'
        else plan['accepted_input_reuse_root'])
    for kind in ['source', 'object']:
        path = base / binding[kind]
        mode = path.stat().st_mode
        assert path.is_file() and not path.is_symlink() and stat.S_ISREG(mode) and mode & 0o222 == 0
        assert path.stat().st_dev == ROOT.stat().st_dev
        assert sha(path) == binding[kind + '_sha256']
        files.append({'module': name, 'kind': kind, 'path': str(path), 'sha256': binding[kind + '_sha256']})
    imports = re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', (base / binding['source']).read_text(), re.M)
    assert imports == binding['imports']
    assert all(x in plan['modules'] for x in imports if x.startswith('P196.'))

assert set(plan['target_order'][:3]) == {'P196.NeutralNineCap.EightBulkNineThirteenTail',
    'P196.NeutralNineCap.EightBulkFirstCropFiveMiddle', 'P196.NeutralNineCap.EightBulkFirstCropFivePredecessors'}
assert plan['target_order'][0] == 'P196.NeutralNineCap.EightBulkNineThirteenTail'
old_pending = old['target_order'][len(master['completed_targets']):]
assert old_pending == plan['target_order'][3:]
endpoints = []
for index, name in enumerate(plan['target_order']):
    binding = plan['targets'][name]
    path = CONTROL / binding['control_source']
    data = path.read_text()
    assert sha(path) == binding['source_sha256']
    imports = re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', data, re.M)
    assert imports == binding['imports']
    assert all(x in plan['modules'] or x in plan['target_order'][:index] for x in imports if x.startswith('P196.'))
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s', data, re.M)
    printed = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', data, re.M)
    namespace = name.removeprefix('P196.')
    assert ('namespace ' + namespace + '\n') in data
    for short in printed:
        if '.' not in short:
            assert data.index('#print axioms ' + short) < data.index('end ' + namespace)
    assert [x if '.' in x else namespace + '.' + x for x in printed] == binding['endpoints']
    endpoints += binding['endpoints']
    if name in old['targets']:
        for key in ['source', 'object', 'imports', 'endpoints', 'role']:
            assert binding[key] == old['targets'][name][key]
        old_source = CONTROL.parent / 'native12_controls' / old['targets'][name]['control_source']
        if name.endswith('.EightBulkSixteenTail'):
            before = old_source.read_text()
            assert before.count('simp only [h0,Nat.reduceAdd,Nat.reduceMod]') == 1
            assert before.count('simp only [h1,Nat.reduceAdd,Nat.reduceMod]') == 1
            fixed = before.replace('simp only [h0,Nat.reduceAdd,Nat.reduceMod]', 'simp only [h0,Nat.reduceAdd,Nat.reduceMod,and_self]')
            fixed = fixed.replace('simp only [h1,Nat.reduceAdd,Nat.reduceMod]', 'simp only [h1,Nat.reduceAdd,Nat.reduceMod,and_self]')
            assert data == fixed
        else:
            assert binding['source_sha256'] == old['targets'][name]['source_sha256']
    for review in binding.get('source_reviews', []):
        assert sha(CONTROL / review['control_path']) == review['sha256']
assert len(endpoints) == len(set(endpoints)) == 96
dedup = read(ROOT / 'persistent_object_dedup_receipt.json')
assert dedup['status'] == 'PASS_ALL_EXACT_BYTES_PRESERVED'
record = {'status': 'PASS_STATIC_NO_GATE_EXECUTION', 'plan_sha256': PLAN_SHA,
    'controller_sha256': GATE_SHA, 'accepted_pairs': 248, 'checked_accepted_files': len(files),
    'targets': 38, 'endpoints': 96, 'historical_moving_pairs': 1,
    'historical_moving_provenance': 'Original two-stage compile/replay evidence with the retained warning; independent exact historical restoration review.',
    'all34_old_unattempted_sources_unchanged': True, 'sixteen_repair_exact_two_simp_lists': True,
    'old10_layers_and3_supplements_unchanged': True, 'separate_native11_completion_preserved': True,
    'all_sources_topologically_ordered': True, 'runtime_hashes_match': True,
    'old_inputs_readonly_regular_files': True, 'storage_reserve': plan['min_free_output_bytes'],
    'free_bytes': shutil.disk_usage(ROOT).free, 'compiler_invocations': 0,
    'official_replays': 0, 'imported_audits': 0, 'query_invocations': 0, 'gate_invocations': 0,
    'persistent_storage_dedup_receipt_sha256': sha(ROOT / 'persistent_object_dedup_receipt.json'),
    'script_sha256': sha(__file__), 'p196_status': 'UNRESOLVED'}
(ROOT / 'native13_root_static_audit.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record))
