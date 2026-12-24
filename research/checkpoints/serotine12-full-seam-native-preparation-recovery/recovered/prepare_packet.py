#!/usr/bin/env python3
"""Static preparation of the separate one-module FullSeamExtraction gate."""
import ast
import copy
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/a43c7950c7f3')
BASE = ROOT / 'lean-work/evidence/PositiveTargetNativeArena64'
SOURCE = ROOT / 'lean-work/evidence/FullSeamExtraction/source-only'
OUT = ROOT / 'lean-work/evidence/FullSeamExtraction/native-preparation'
MODULE = 'P196.NeutralNineLeftCharge.FullSeamExtraction'
SOURCE_SHA = '2596b7cb58bc586369261b7f1f3cf115d71183c185b5aa446081ff15613eacc3'
BASE_CONTROLLER_SHA = 'fbfc822bb6b30d119198bd73cdb5e3fdb7efb73ef348826eac500b8072873fc3'
BASE_PLAN_SHA = '7a2cf0bd74646199f0dcc5698b8f8aedb7e1ef4dc3d5e905f1adbed162328c92'
BASE_REVIEW_SHA = '3206995e9a0abd4ca1fa1ace58fffd3952ea0aa03631641e4b56ac9608305ee9'
MANIFEST_SHA = '2659d8194cc52526224e2f8a471b76ba5b8a04b796da3bb01d626fccfc29549a'
CLOSURE_SHA = 'd84917fed3bf00be4e34ef92bbb1ce7f63e91d987881b171a128d7b5f1ce60b3'
REGISTRY_SHA = 'be13cdaac96ba533fb490796683f0be49df7485344479e36ff85147b3671e5b5'
REVIEW_SHA = 'c8c0d92d27a39b65f0b29b688692d7c068a13c73de70512ce60e50f2d02b7067'
READY_SHA = '686e2d177a5add539bd82ffaf5472f90b7c9b45f55a03df248f14aec391ea41e'


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def pin(path, expected):
    path = Path(path)
    assert path.is_file() and not path.is_symlink(), str(path)
    actual = sha(path)
    assert actual == expected, (str(path), expected, actual)
    return {'path': str(path), 'sha256': actual, 'bytes': path.stat().st_size}


def frozen_write(path, text):
    if path.exists():
        assert path.read_text() == text, 'Refuse differing prepared artifact: ' + str(path)
    else:
        path.write_text(text)


def write_json(path, value):
    frozen_write(path, json.dumps(value, indent=2, sort_keys=True) + '\n')


def replace_once(text, old, new):
    assert text.count(old) == 1, repr(old)
    return text.replace(old, new, 1)


def same_ast(left, right):
    return ast.dump(left, include_attributes=False) == ast.dump(right, include_attributes=False)


base_controller_pin = pin(BASE / 'direct_controller.py', BASE_CONTROLLER_SHA)
base_plan_pin = pin(BASE / 'plan.json', BASE_PLAN_SHA)
base_review_pin = pin(BASE / 'independent-research-map-review.json', BASE_REVIEW_SHA)
manifest_pin = pin(SOURCE / 'manifest.json', MANIFEST_SHA)
closure_pin = pin(SOURCE / 'source-closure.json', CLOSURE_SHA)
registry_pin = pin(SOURCE / 'registry-fragment.json', REGISTRY_SHA)
review_pin = pin(SOURCE / 'independent-research-map-review.json', REVIEW_SHA)
ready_pin = pin(ROOT / 'lean-work/closure_ready.json', READY_SHA)
manifest = json.loads(Path(manifest_pin['path']).read_text())
closure = json.loads(Path(closure_pin['path']).read_text())
registry = json.loads(Path(registry_pin['path']).read_text())
review = json.loads(Path(review_pin['path']).read_text())
ready = json.loads(Path(ready_pin['path']).read_text())
base_plan = json.loads(Path(base_plan_pin['path']).read_text())
assert manifest['module'] == MODULE and manifest['source_sha256'] == SOURCE_SHA
assert manifest['new_modules'] == 1 and manifest['new_endpoints'] == 5
assert manifest['accepted_dependency_modules'] == 94 and len(closure) == 95
assert ready['status'] == 'COMPLETE_EXACT_ACCEPTED_SOURCE_OBJECT_CLOSURE_READY'
assert ready['module_count'] == 120
assert review['source_sha256'] == SOURCE_SHA and review['endpoints'] == manifest['endpoints']
assert review['status'] == 'SOURCE_AND_SEMANTIC_REVIEW_PASS_NOT_COMPILED'
assert len(registry['modules']) == 1 and registry['modules'][0]['module'] == MODULE
assert registry['modules'][0]['endpoints'] == manifest['endpoints']
argument_pin = pin(manifest['argument_path'], manifest['argument_sha256'])
source_pin = pin(manifest['source'], SOURCE_SHA)
snapshot_pin = pin(manifest['snapshot'], SOURCE_SHA)
assert closure[MODULE]['source_sha256'] == SOURCE_SHA

original = (BASE / 'direct_controller.py').read_text()
controller = replace_once(original,
    'Five-target arena64 repair; invoke only after root obtains a fresh repair lease.',
    'One-module FullSeamExtraction gate; invoke only after root obtains a separate live lease.')
controller = replace_once(controller, 'p196-positive-target-direct-receipt-v1',
                          'p196-full-seam-direct-receipt-v1')
controller = replace_once(controller, 'p196-positive-target-direct-plan-v1',
                          'p196-full-seam-direct-plan-v1')
controller = replace_once(controller,
    "len(self.plan['accepted']) == 120 and len(self.plan['targets']) == 5",
    "len(self.plan['accepted']) == 94 and len(self.plan['targets']) == 1")
controller = replace_once(controller, 'Reviewed120-accepted/five-target scope differs',
                          'Reviewed94-accepted/one-target scope differs')
controller = replace_once(controller,
    "sum(len(r['endpoints']) for r in self.plan['targets']) == 11",
    "sum(len(r['endpoints']) for r in self.plan['targets']) == 5")
controller = replace_once(controller, 'Reviewed eleven-endpoint scope differs',
                          'Reviewed five-endpoint scope differs')
controller = replace_once(controller, 'len(names) == len(set(names)) == 125',
                          'len(names) == len(set(names)) == 95')
controller = replace_once(controller, "'p196_sources': 125, 'accepted_original_objects': 120,",
                          "'p196_sources': 95, 'accepted_original_objects': 94,")

old_ast = ast.parse(original)
new_ast = ast.parse(controller)
old_cls = next(n for n in old_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Controller')
new_cls = next(n for n in new_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Controller')
old_methods = {n.name: n for n in old_cls.body if isinstance(n, ast.FunctionDef)}
new_methods = {n.name: n for n in new_cls.body if isinstance(n, ast.FunctionDef)}
assert old_methods.keys() == new_methods.keys()
changed = sorted(name for name in old_methods if not same_ast(old_methods[name], new_methods[name]))
assert changed == ['__init__', 'check_integrity', 'setup', 'validate_scope'], changed
old_other = [n for n in old_ast.body if not isinstance(n, ast.Expr) and n is not old_cls]
new_other = [n for n in new_ast.body if not isinstance(n, ast.Expr) and n is not new_cls]
assert len(old_other) == len(new_other)
assert all(same_ast(a, b) for a, b in zip(old_other, new_other))
for name in ['environment', 'child_limits', 'run_stage', 'gate', 'preserve_failure',
             'kill_own_child', 'link_exact', 'copy_exact']:
    assert same_ast(old_methods[name], new_methods[name]), name
OUT.mkdir(parents=True, exist_ok=True)
frozen_write(OUT / 'direct_controller.py', controller)
frozen_write(OUT / 'controller.patch', ''.join(difflib.unified_diff(
    original.splitlines(keepends=True), controller.splitlines(keepends=True),
    fromfile=str(BASE / 'direct_controller.py'), tofile=str(OUT / 'direct_controller.py'))))

parser_pin = pin(base_plan['source_parser']['path'], base_plan['source_parser']['sha256'])
spec = importlib.util.spec_from_file_location('p196_full_seam_static_source_rules', parser_pin['path'])
rules = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rules)
accepted = []
bindings = []
for name, row in sorted(closure.items()):
    text = Path(row['source']).read_text()
    assert sorted(rules.imports(text)) == sorted(row['imports']), name
    if name == MODULE:
        assert not list(rules.banned_matches(rules.strip(text))), name
        assert not list(rules.meta_matches(rules.strip(text))), name
        continue
    assert name in ready['modules'], name
    actual = ready['modules'][name]
    assert row['source_sha256'] == actual['source_sha256'], name
    assert row['object_sha256'] == actual['object_sha256'], name
    pin(row['source'], row['source_sha256'])
    pin(row['object'], row['object_sha256'])
    accepted.append({
        'module': name, 'imports': row['imports'],
        'source_path': row['source'], 'source_relative': name.replace('.', '/') + '.lean',
        'source_sha256': row['source_sha256'],
        'object_path': row['object'], 'object_relative': name.replace('.', '/') + '.olean',
        'object_sha256': row['object_sha256'],
    })
    bindings.append({'module': name, 'source_path': row['source'],
                     'source_sha256': row['source_sha256'], 'object_path': row['object'],
                     'object_sha256': row['object_sha256'],
                     'parent_receipt_module': name, 'new_compilation': False, 'new_replay': False})
assert len(accepted) == 94
target = {'module': MODULE, 'imports': closure[MODULE]['imports'],
          'source_path': manifest['source'], 'snapshot_path': manifest['snapshot'],
          'source_relative': MODULE.replace('.', '/') + '.lean',
          'object_relative': MODULE.replace('.', '/') + '.olean',
          'source_sha256': SOURCE_SHA, 'endpoints': manifest['endpoints']}
names = {r['module'] for r in accepted} | {MODULE}
assert len(names) == 95
for row in accepted + [target]:
    assert all(not dep.startswith('P196.') or dep in names for dep in row['imports']), row['module']
assert all(not dep.startswith('P196.') or dep in names - {MODULE} for dep in target['imports'])
assert not any(name.startswith(MODULE + '.') for name in names)
assert len(set(target['endpoints'])) == 5
assert not any(name.startswith('P196.NeutralNineBoundaryClock.PredecessorTrace.PositiveTarget') for name in names)

dependency_receipt = {
    'schema': 'p196-full-seam-accepted-dependency-intake-v1',
    'status': 'EXACT_ACCEPTED_INPUT_BINDINGS_CHECKED_NO_NEW_REPLAY',
    'accepted_parent_receipt': ready_pin, 'frozen_source_closure': closure_pin,
    'frozen_source_manifest': manifest_pin, 'module_count': 94, 'modules': bindings,
    'sources_and_objects_rehashed': 188, 'new_compilations': 0, 'new_replays': 0,
    'new_axiom_audits': 0, 'pending_positive_target_dependencies': [],
    'target_acceptance_claim': False,
}
write_json(OUT / 'dependency_receipt.json', dependency_receipt)
dependency_pin = pin(OUT / 'dependency_receipt.json', sha(OUT / 'dependency_receipt.json'))

selected_controls = []
wanted = {
    '/workspace/scratch/c6668223745c/p196-algorithm/tools/verify.py',
    '/workspace/scratch/c6668223745c/p196-algorithm/tools/lean_source.py',
    str(ROOT / 'lean-work/closure_ready.json'),
    '/workspace/scratch/ffba608bf883/native_runtime/NATIVE_RUNTIME_READY.json',
    '/workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json',
}
for item in base_plan['controls']:
    if item['path'] in wanted:
        selected_controls.append(pin(item['path'], item['sha256']))
assert {item['path'] for item in selected_controls} == wanted
controls = selected_controls + [parser_pin, base_controller_pin, base_plan_pin, base_review_pin,
    manifest_pin, closure_pin, registry_pin, review_pin, argument_pin, dependency_pin,
    pin(Path(__file__).resolve(), sha(__file__))]
assert len(controls) == len({r['path'] for r in controls})
runtime = copy.deepcopy(base_plan['runtime'])
for record in runtime['hashed_files']:
    pin(record['path'], record['sha256'])
plan = {
    'schema': 'p196-full-seam-direct-plan-v1', 'status': 'PREPARED_NO_NATIVE_EXECUTION',
    'scope': 'Separate FullSeamExtraction: exactly one frozen module, five endpoints, and 94 accepted dependency pairs.',
    'queue_allocation': {'slot': None, 'launch_authority': 'Root must obtain a separate live service fence',
                         'service_fence_claimed_by_this_preparation': False},
    'controller_sha256': sha(OUT / 'direct_controller.py'),
    'controller_reference_sources': [base_controller_pin, base_review_pin],
    'limits': copy.deepcopy(base_plan['limits']),
    'allocator_environment': copy.deepcopy(base_plan['allocator_environment']),
    'allowed_axioms': copy.deepcopy(base_plan['allowed_axioms']),
    'runtime': runtime, 'source_parser': copy.deepcopy(base_plan['source_parser']),
    'accepted': accepted, 'targets': [target], 'controls': controls,
    'output_parent': str(OUT / 'runs'), 'accepted_dependency_receipt': dependency_pin,
    'source_semantic_review': review_pin, 'frozen_source_manifest': manifest_pin,
    'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
    'accepted_pair_staging': base_plan['accepted_pair_staging'],
    'all_P196_imports_already_accepted': True, 'pending_positive_target_dependencies': [],
    'native_commands_run_during_preparation': [],
}
assert plan['limits'] == base_plan['limits']
assert plan['allocator_environment'] == {'MIMALLOC_ARENA_RESERVE': '64M'}
assert plan['runtime'] == base_plan['runtime'] and plan['allowed_axioms'] == base_plan['allowed_axioms']
write_json(OUT / 'plan.json', plan)
plan_hash = sha(OUT / 'plan.json')

output = OUT / 'runs/attempt01'
directory = output / 'targets/00_FullSeamExtraction'
audit_text = 'import ' + MODULE + '\n' + ''.join('#print axioms ' + e + '\n' for e in target['endpoints'])
commands = {
    'status': 'EXACT_PLANNED_ARGUMENTS_NOT_EXECUTED_SEPARATE_LEASE_REQUIRED',
    'output_directory_if_launched': str(output), 'plan_sha256': plan_hash,
    'controller_sha256': plan['controller_sha256'],
    'allocator_environment': plan['allocator_environment'],
    'root_launch_arguments': ['python3', str(OUT / 'direct_controller.py'), '--plan', str(OUT / 'plan.json'),
        '--plan-sha256', plan_hash, '--output', str(output), '--cpu', 'CPU_FROM_SEPARATE_ROOT_LEASE',
        '--ticket', 'ROOT_CONFIRMED_SEPARATE_FULL_SEAM_SERVICE_FENCE_REFERENCE'],
    'module_commands': [{'module': MODULE, 'source_sha256': SOURCE_SHA, 'cwd': str(output / 'lean'),
        'commands': [
            {'stage': 'strict_compile', 'argv': [runtime['lean'], '-j1', '-DwarningAsError=true', '-o',
                target['object_relative'], target['source_relative']], 'log': str(directory / 'strict.log')},
            {'stage': 'official_same_object_replay', 'argv': [runtime['checker'], '-v', MODULE],
                'log': str(directory / 'replay.log')},
            {'stage': 'imported_endpoint_axiom_audit', 'argv': [runtime['lean'], '-j1', '-DwarningAsError=true',
                str(directory / 'Audit.lean')], 'log': str(directory / 'audit.log'), 'audit_source': audit_text},
        ]}],
    'native_commands_run': [], 'preparation_grants_no_launch': True,
}
write_json(OUT / 'planned_commands.json', commands)

assert sha(BASE / 'direct_controller.py') == BASE_CONTROLLER_SHA
assert sha(BASE / 'plan.json') == BASE_PLAN_SHA
assert sha(manifest['source']) == SOURCE_SHA and sha(manifest['snapshot']) == SOURCE_SHA
assert not (OUT / 'runs').exists()
receipt = {
    'schema': 'p196-full-seam-static-preparation-v1',
    'status': 'STATIC_PREPARATION_PASSED_NOT_EXECUTED',
    'controller': pin(OUT / 'direct_controller.py', plan['controller_sha256']),
    'plan': pin(OUT / 'plan.json', plan_hash), 'reference_controller': base_controller_pin,
    'source': source_pin, 'snapshot': snapshot_pin, 'source_review': review_pin,
    'dependency_receipt': dependency_pin, 'accepted_dependency_pair_count': 94,
    'new_module_count': 1, 'endpoint_count': 5,
    'changed_controller_methods_only_inventory_schema_or_counts': changed,
    'unchanged_native_gate_allocator_limits_replay_audit_failure_methods': True,
    'unchanged_top_level_functions_and_constants': True,
    'source_import_closure_complete': True, 'source_lexical_checks_passed': True,
    'pending_positive_target_dependencies': [],
    'resource_limits': plan['limits'], 'allocator_environment': plan['allocator_environment'],
    'controls_hashed': len(controls), 'runtime_files_hashed': len(runtime['hashed_files']),
    'original_arena64_controller_and_plan_unchanged': True,
    'frozen_full_seam_source_unchanged': True, 'native_output_parent_created': False,
    'native_invocations': 0, 'compiler_version_probes': 0, 'controller_imports_or_launches': 0,
    'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
    'separate_root_live_lease_required': True, 'P196': 'UNRESOLVED',
}
write_json(OUT / 'preparation_receipt.json', receipt)
print(json.dumps(receipt, indent=2, sort_keys=True))
