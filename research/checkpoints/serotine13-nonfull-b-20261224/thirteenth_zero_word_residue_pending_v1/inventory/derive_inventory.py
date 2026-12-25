from pathlib import Path
from collections import Counter
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
BASE = ROOT / 'p196_backward_pending_inventory_v1'
PREVIOUS = ROOT / 'p196_backward_pending_addendum_v1'


def identity(path):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}


assert identity(BASE / 'inventory.json')['sha256'] == '83610f2592e5421af4ef6dbcd3dae526a136dae49ab87c22abbe66bc604c9fe0'
assert identity(BASE / 'source_closure.json')['sha256'] == 'a7a4b12bb69581f6890ef064baf145407fae5fc8eaf7c29f8975334c8980bfe8'
base = json.loads((BASE / 'inventory.json').read_text())
previous = json.loads((PREVIOUS / 'inventory_addendum.json').read_text())
rows = json.loads((BASE / 'source_closure.json').read_text())
previous_rows = json.loads((PREVIOUS / 'additional_source_rows.json').read_text())
assert len(rows) == 194 and len(previous_rows) == 2
assert previous['combined_project_closure_count'] == 196
assert previous['combined_new_lane_modules'] == 10
assert previous['combined_new_lane_endpoints'] == 26
catalog = {row['module']: row for row in rows + previous_rows}
assert len(catalog) == 196
for name, sha in [
    ('BOriginalThirteenthBackwardEntry', '52744a1b55f04341d640703e917d737b0d72459935007f6652818bfa8e3dc4d0'),
    ('BThirteenthBackwardResidue', '885c2a7a0dcc3f1f56c0da5ebfd6585bd1a0826221a5224aa4d62735982c873f')]:
    assert catalog['P196Research13.' + name]['source']['sha256'] == sha

new = []
for name, folder, count, sha in [
    ('BThirteenthActualZeroWord', 'p196_thirteenth_actual_zero_word', 1,
     '40685fb65de8b16defbe516e8e6ddca39a474e1e47c185a37ba69fc21292e7cc'),
    ('BThirteenthBackwardResidueSearch', 'p196_thirteenth_backward_residue_search', 2,
     '7a7e89cc8ace02f867067113f052a61888aa8de0b01092a8647197f413ae7c22'),
    ('BOriginalThirteenthBackwardWord', 'p196_original_thirteenth_backward_word', 1,
     'cd6049a907bbad7a25efecc04312dd2d445a629b1b0eba538d817e54eeb50354')]:
    module = 'P196Research13.' + name
    source_path = ROOT / folder / (name + '.lean.txt')
    audit_path = ROOT / folder / (name + '.ImportedAudit.lean.txt')
    source, audit = source_path.read_text(), audit_path.read_text()
    assert identity(source_path)['sha256'] == sha
    namespaces = re.findall(r'^namespace\s+(\S+)\s*$', source, re.M)
    assert len(namespaces) == 1
    declarations = re.findall(r'^theorem\s+(\S+)', source, re.M)
    examples = re.findall(r'^example\s+([\s\S]+?) :=\n', audit, re.M)
    printed = re.findall(r'^#print axioms\s+(\S+)\s*$', audit, re.M)
    assert len(declarations) == len(examples) == len(printed) == count
    assert [x.split('.')[-1] for x in printed] == declarations
    assert re.findall(r'^import\s+(\S+)\s*$', audit, re.M) == [module]
    for declaration, example in zip(declarations, examples):
        header = re.search(r'^theorem ' + re.escape(declaration) + r'\s+([\s\S]+?) := by\n', source, re.M)
        assert header, declaration
        normalize = lambda text: re.sub(r'\s+', '', re.sub(r'\b_(h(?:t|can|p|c|pal))\b', r'\1', text))
        assert normalize(header.group(1)) == normalize(example), declaration
    assert not re.search(r'\b(sorry|admit|native_decide)\b', source)
    assert not re.search(r'^\s*(axiom|opaque)\b', source, re.M)
    row = {
        'module': module,
        'category': 'additive_ordered_zero_word_and_residue',
        'status': 'SOURCE_ONLY_NATIVE_PENDING',
        'source': identity(source_path),
        'audit': identity(audit_path),
        'namespace': namespaces[0],
        'imports': re.findall(r'^import\s+(\S+)\s*$', source, re.M),
        'typed_examples': count,
        'audited_endpoints': [namespaces[0] + '.' + x for x in declarations],
        'complete_type_comparison': 'EXACT_AFTER_UNUSED_BINDER_UNDERSCORE_RENAMING',
        'native_processes': 0,
        'object_sha256': None,
        'object_acceptance_claim': False,
    }
    assert module not in catalog
    catalog[module] = row
    new.append(row)

seen, active, order, runtime = set(), set(), [], set()


def visit(module):
    if module == 'Std':
        runtime.add(module)
        return
    if module in seen:
        return
    assert module in catalog and module not in active, module
    active.add(module)
    for dep in catalog[module]['imports']:
        visit(dep)
    active.remove(module)
    seen.add(module)
    order.append(module)


targets = previous['combined_new_module_order'] + [row['module'] for row in new]
for module in targets:
    visit(module)
assert len(targets) == 13 and len(order) == 199
assert set(order) == set(catalog)
assert sum(catalog[module]['typed_examples'] for module in targets) == 30
result = {
    'schema': 'p196-r13-ordered-zero-word-residue-additive-inventory-v1',
    'status': 'SOURCE_ONLY_NOT_A_RELEASE',
    'immutable_previous_commit': 'e0c543a4ee013cfc1504ce87e583e97f09f9cb1d',
    'immutable_base8_commit': 'e06a7af43d0c1b2df76d4fa58dd05912f9360135',
    'previous_inventory': identity(PREVIOUS / 'inventory_addendum.json'),
    'previous_additional_rows': identity(PREVIOUS / 'additional_source_rows.json'),
    'base_source_closure': identity(BASE / 'source_closure.json'),
    'addition_module_count': 3,
    'addition_endpoint_count': 4,
    'addition_modules_in_dependency_order': new,
    'combined_pending_lane_modules': 13,
    'combined_pending_lane_endpoints': 30,
    'combined_project_closure_count': 199,
    'combined_module_order': [module for module in order if module in targets],
    'category_counts': dict(Counter(catalog[module]['category'] for module in order)),
    'accepted_dependency_identities_reused': 181,
    'pending_fixed12_prerequisites_unchanged': previous['pending_fixed12_prerequisites_unchanged'],
    'runtime_imports_bound_to_existing_pinned_runtime': sorted(runtime),
    'fixed12_modules50_endpoints_unchanged': True,
    'immutable8_modules23_endpoints_unchanged': True,
    'immutable2_modules3_endpoints_unchanged': True,
    'exact_word_binding': 'SevenColumnProjection.segment (q 0) 2 m',
    'exact_terminal_binding': 'q 0 (m + 2) = 2 * e13 (m + 2)',
    'exact_residue_binding': '(11 - e13 (m + 2)) % 11 rewinds to 2 along the SAME labelled path',
    'new_native_processes': 0,
    'new_physical_queries': 0,
    'new_ordinary_orbit_evaluations': 0,
    'new_object_restores': 0,
    'ref_mutations': 0,
    'workflow_changes': 0,
    'claim_limits': 'No closure, saved graph completeness, residue-mask verification, original196 exclusion or P196 resolution is asserted.'
}
for filename, value in [('inventory_addendum.json', result), ('additional_source_rows.json', new)]:
    path = OUT / filename
    assert not path.exists()
    path.write_text(json.dumps(value, indent=2) + '\n')

receipt = {
    'status': 'SOURCE_IDENTITY_FULL_TYPE_AND_ADDITIVE_CLOSURE_PASSED',
    'script': identity(Path(__file__)),
    'outputs': [identity(OUT / 'inventory_addendum.json'), identity(OUT / 'additional_source_rows.json')],
    'new_modules': 3,
    'new_endpoints': 4,
    'combined_pending_modules': 13,
    'combined_pending_endpoints': 30,
    'combined_project_closure': 199,
    'native_processes': 0,
    'physical_queries': 0,
    'source_changes': 0,
    'audit_changes': 0,
}
path = OUT / 'derivation_receipt.json'
assert not path.exists()
path.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'receipt': identity(path), 'new_modules': 3, 'new_endpoints': 4, 'closure': 199}, indent=2))
