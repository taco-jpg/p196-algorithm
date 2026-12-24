#!/usr/bin/env python3
"""Prepare an allocator-only clone by static text/AST/hash checks. No native run."""
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path


ROOT = Path('/workspace/scratch/a43c7950c7f3')
OLD = ROOT / 'lean-work/evidence/PositiveTargetNative'
NEW = ROOT / 'lean-work/evidence/PositiveTargetNativeArena64'
OLD_CONTROLLER = '2dae5f330fe84886598f6026f72cd4bdfc957bc6fbd288d145d8dead30f06d7d'
OLD_PLAN = '38d1176bf1e213d4b2f658054944150d69880dc077afde678f1518416293497e'
OLD_COMMANDS = '4de98cf054d092b894ac1fa40a41e4bd96c1ad33522246696a29ed56168a5823'
DIAGNOSIS = 'fe754eed2a30d7c5fca23f2099d3cfeb29d71df7514e651cc411b9cc3339cd51'
FAILURE_RECEIPT = '47da330b9fcf11a4a42d06b4e4bc3342d477d89836297cf7e86142c60cbe26b3'
ALLOCATOR_ENV = {'MIMALLOC_ARENA_RESERVE': '64M'}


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
        assert path.read_text() == text, 'Refuse differing prepared file: ' + str(path)
    else:
        path.write_text(text)


def write_json(path, obj):
    frozen_write(path, json.dumps(obj, indent=2, sort_keys=True) + '\n')


def replace_once(text, old, new):
    assert text.count(old) == 1, repr(old)
    return text.replace(old, new, 1)


def ast_equal(left, right):
    return ast.dump(left, include_attributes=False) == ast.dump(right, include_attributes=False)


def replace_paths(value, old, new):
    if isinstance(value, str):
        return value.replace(old, new)
    if isinstance(value, list):
        return [replace_paths(item, old, new) for item in value]
    if isinstance(value, dict):
        return {key: replace_paths(item, old, new) for key, item in value.items()}
    return value


old_controller_pin = pin(OLD / 'direct_controller.py', OLD_CONTROLLER)
old_plan_pin = pin(OLD / 'plan.json', OLD_PLAN)
old_commands_pin = pin(OLD / 'planned_commands.json', OLD_COMMANDS)
diag_dir = OLD / 'static-diagnosis'
diagnosis_pin = pin(diag_dir / 'diagnosis.json', DIAGNOSIS)
diagnosis = json.loads((diag_dir / 'diagnosis.json').read_text())
assert diagnosis['status'] == 'INFERENCE_NOT_CONFIRMED'
assert diagnosis['option_units_evidence']['exact_environment_addition'] == ALLOCATOR_ENV
assert diagnosis['option_units_evidence']['reservation_bytes_after_change'] == 67108864
assert diagnosis['static_findings']['mimalloc_version_macro'] == 223
assert diagnosis['static_findings']['arena_default_internal_KiB'] == 1048576
artifact_pins = [pin(diag_dir / name, record['sha256'])
                 for name, record in sorted(diagnosis['static_artifacts'].items())]
header_pin = pin(diagnosis['static_bindings']['mimalloc_header'],
                 diagnosis['static_bindings']['mimalloc_header_sha256'])
header = Path(header_pin['path']).read_text()
assert '#define MI_MALLOC_VERSION 223' in header
assert 'mi_option_arena_reserve' in header and 'KiB' in header
failure_pin = pin(OLD / 'runs/slot030-attempt01/receipt.json', FAILURE_RECEIPT)
failure_log_pin = pin(OLD / 'runs/slot030-attempt01/targets/00_PositiveTarget/strict.log',
                      'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855')

original_text = (OLD / 'direct_controller.py').read_text()
new_text = replace_once(original_text,
    'Five-target direct gate; invoke only after root obtains native slot030.',
    'Five-target arena64 repair; invoke only after root obtains a fresh repair lease.')
new_text = replace_once(new_text,
    "ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}",
    "ALLOCATOR_ENV = {'MIMALLOC_ARENA_RESERVE': '64M'}\n"
    "ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}")
new_text = replace_once(new_text,
    "            'requested_cpu': args.cpu, 'limits': LIMITS,\n",
    "            'requested_cpu': args.cpu, 'limits': LIMITS,\n"
    "            'allocator_environment': dict(ALLOCATOR_ENV),\n")
new_text = replace_once(new_text,
    "        require(self.plan['limits'] == LIMITS, 'Resource limits differ')\n",
    "        require(self.plan['limits'] == LIMITS, 'Resource limits differ')\n"
    "        require(self.plan['allocator_environment'] == ALLOCATOR_ENV,\n"
    "                'Reviewed allocator environment differs')\n")
new_text = replace_once(new_text,
    "                'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8'}\n",
    "                'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', **ALLOCATOR_ENV}\n")

old_ast = ast.parse(original_text)
new_ast = ast.parse(new_text)
old_functions = {node.name: node for node in old_ast.body if isinstance(node, ast.FunctionDef)}
new_functions = {node.name: node for node in new_ast.body if isinstance(node, ast.FunctionDef)}
assert old_functions.keys() == new_functions.keys()
assert all(ast_equal(node, new_functions[name]) for name, node in old_functions.items())
old_classes = {node.name: node for node in old_ast.body if isinstance(node, ast.ClassDef)}
new_classes = {node.name: node for node in new_ast.body if isinstance(node, ast.ClassDef)}
assert old_classes.keys() == new_classes.keys()
assert ast_equal(old_classes['GateFailure'], new_classes['GateFailure'])
old_methods = {node.name: node for node in old_classes['Controller'].body if isinstance(node, ast.FunctionDef)}
new_methods = {node.name: node for node in new_classes['Controller'].body if isinstance(node, ast.FunctionDef)}
assert old_methods.keys() == new_methods.keys()
changed_methods = sorted(name for name in old_methods if not ast_equal(old_methods[name], new_methods[name]))
assert changed_methods == ['__init__', 'environment', 'setup'], changed_methods
old_assignments = [node for node in old_ast.body if isinstance(node, ast.Assign)]
new_assignments = [node for node in new_ast.body if isinstance(node, ast.Assign)]
allocator_assignments = [node for node in new_assignments
    if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
    and node.targets[0].id == 'ALLOCATOR_ENV']
assert len(allocator_assignments) == 1
assert ast.literal_eval(allocator_assignments[0].value) == ALLOCATOR_ENV
new_existing_assignments = [node for node in new_assignments if node not in allocator_assignments]
assert len(new_existing_assignments) == len(old_assignments)
assert all(ast_equal(left, right) for left, right in zip(old_assignments, new_existing_assignments))
old_return = next(node for node in ast.walk(old_methods['environment']) if isinstance(node, ast.Return))
new_return = next(node for node in ast.walk(new_methods['environment']) if isinstance(node, ast.Return))
assert isinstance(old_return.value, ast.Dict) and isinstance(new_return.value, ast.Dict)
assert new_return.value.keys[-1] is None
assert isinstance(new_return.value.values[-1], ast.Name)
assert new_return.value.values[-1].id == 'ALLOCATOR_ENV'
assert ast_equal(old_return.value, ast.Dict(keys=new_return.value.keys[:-1], values=new_return.value.values[:-1]))

NEW.mkdir(parents=True, exist_ok=True)
frozen_write(NEW / 'direct_controller.py', new_text)
frozen_write(NEW / 'controller.patch', ''.join(difflib.unified_diff(
    original_text.splitlines(keepends=True), new_text.splitlines(keepends=True),
    fromfile=str(OLD / 'direct_controller.py'), tofile=str(NEW / 'direct_controller.py'))))
new_controller_hash = sha(NEW / 'direct_controller.py')

old_plan = json.loads((OLD / 'plan.json').read_text())
assert old_plan['controller_sha256'] == OLD_CONTROLLER
assert len(old_plan['accepted']) == 120 and len(old_plan['targets']) == 5
assert sum(len(row['endpoints']) for row in old_plan['targets']) == 11
for row in old_plan['accepted']:
    pin(row['source_path'], row['source_sha256'])
    pin(row['object_path'], row['object_sha256'])
for row in old_plan['targets']:
    pin(row['source_path'], row['source_sha256'])
    pin(row['snapshot_path'], row['source_sha256'])
for record in old_plan['controls'] + old_plan['runtime']['hashed_files']:
    pin(record['path'], record['sha256'])

new_plan = copy.deepcopy(old_plan)
new_plan['scope'] = ('Fresh repair lease required: exactly the original five frozen positive-target '
                     'modules and eleven endpoints; allocator environment only.')
new_plan['queue_allocation'] = {
    'slot': None, 'prior_slot': '030', 'prior_terminal_status': 'FAILED',
    'launch_authority': 'Root must acquire and confirm a fresh repair service fence',
    'service_fence_claimed_by_this_preparation': False,
}
new_plan['controller_sha256'] = new_controller_hash
new_plan['allocator_environment'] = ALLOCATOR_ENV
new_plan['output_parent'] = str(NEW / 'runs')
new_plan['runtime_repair'] = {
    'kind': 'EXPLICIT_ALLOCATOR_ARENA_RESERVATION_ONLY',
    'original_controller': old_controller_pin, 'original_plan': old_plan_pin,
    'original_planned_commands': old_commands_pin,
    'prior_failed_receipt': failure_pin, 'prior_failed_strict_log': failure_log_pin,
    'static_diagnosis': diagnosis_pin, 'diagnosis_status': 'INFERENCE_NOT_CONFIRMED',
    'option_literal': '64M', 'reservation_internal_KiB': 65536, 'reservation_bytes': 67108864,
    'source_changes': 0, 'endpoint_changes': 0, 'resource_limit_changes': 0,
    'checker_or_audit_changes': 0, 'native_retries_during_preparation': 0,
}
repair_controls = [old_controller_pin, old_plan_pin, old_commands_pin, diagnosis_pin,
                   header_pin, failure_pin, failure_log_pin] + artifact_pins
repair_controls.append(pin(Path(__file__).resolve(), sha(__file__)))
assert not ({row['path'] for row in old_plan['controls']} & {row['path'] for row in repair_controls})
new_plan['controls'] += repair_controls
for key in ['accepted', 'targets', 'limits', 'allowed_axioms', 'runtime', 'source_parser']:
    assert new_plan[key] == old_plan[key], key
assert new_plan['controls'][:len(old_plan['controls'])] == old_plan['controls']
permitted_plan_changes = {'scope', 'queue_allocation', 'controller_sha256', 'allocator_environment',
                          'output_parent', 'runtime_repair', 'controls'}
changed_plan_keys = {key for key in old_plan.keys() | new_plan.keys()
                    if old_plan.get(key) != new_plan.get(key)}
assert changed_plan_keys == permitted_plan_changes, changed_plan_keys
write_json(NEW / 'plan.json', new_plan)
new_plan_hash = sha(NEW / 'plan.json')

old_commands = json.loads((OLD / 'planned_commands.json').read_text())
old_output = old_commands['output_directory_if_launched']
new_output = str(NEW / 'runs/repair-attempt01')
new_commands = replace_paths(old_commands, old_output, new_output)
new_commands['status'] = 'EXACT_PLANNED_ARGUMENTS_NOT_EXECUTED_FRESH_LEASE_REQUIRED'
new_commands['plan_sha256'] = new_plan_hash
new_commands['controller_sha256'] = new_controller_hash
new_commands['root_launch_arguments'] = [
    'python3', str(NEW / 'direct_controller.py'), '--plan', str(NEW / 'plan.json'),
    '--plan-sha256', new_plan_hash, '--output', new_output,
    '--cpu', 'CPU_FROM_FRESH_ROOT_REPAIR_LEASE',
    '--ticket', 'ROOT_CONFIRMED_FRESH_REPAIR_SERVICE_FENCE_REFERENCE',
]
new_commands['allocator_environment'] = ALLOCATOR_ENV
new_commands['allocator_reservation_bytes'] = 67108864
assert new_commands['module_commands'] == replace_paths(old_commands['module_commands'], old_output, new_output)
assert new_commands['native_commands_run'] == [] and new_commands['preparation_grants_no_launch'] is True
write_json(NEW / 'planned_commands.json', new_commands)

assert sha(OLD / 'direct_controller.py') == OLD_CONTROLLER
assert sha(OLD / 'plan.json') == OLD_PLAN
assert sha(OLD / 'planned_commands.json') == OLD_COMMANDS
assert not (NEW / 'runs').exists(), 'Preparation must not create a native output directory'
receipt = {
    'schema': 'p196-positive-target-arena64-preparation-v1',
    'status': 'STATIC_PREPARATION_PASSED_NOT_EXECUTED',
    'original_controller': old_controller_pin, 'original_plan': old_plan_pin,
    'new_controller': pin(NEW / 'direct_controller.py', new_controller_hash),
    'new_plan': pin(NEW / 'plan.json', new_plan_hash),
    'planned_commands': pin(NEW / 'planned_commands.json', sha(NEW / 'planned_commands.json')),
    'patch': pin(NEW / 'controller.patch', sha(NEW / 'controller.patch')),
    'preparation_script': pin(Path(__file__).resolve(), sha(__file__)),
    'allocator_environment': ALLOCATOR_ENV, 'reservation_bytes': 67108864,
    'static_diagnosis': diagnosis_pin, 'diagnosis_status': 'INFERENCE_NOT_CONFIRMED',
    'accepted_pairs_rehashed': 120, 'target_sources_and_snapshots_rehashed': 5,
    'unchanged_endpoint_count': 11,
    'original_control_and_runtime_files_rehashed': len(old_plan['controls']) + len(old_plan['runtime']['hashed_files']),
    'repair_control_files_rehashed': len(repair_controls),
    'ast_changed_controller_methods': changed_methods,
    'ast_all_other_controller_methods_unchanged': True,
    'ast_all_existing_top_level_functions_and_assignments_unchanged': True,
    'ast_environment_is_original_plus_exact_allocator_mapping': True,
    'plan_changed_keys': sorted(changed_plan_keys),
    'limits_unchanged': old_plan['limits'],
    'original_controller_plan_commands_unchanged': True,
    'module_commands_unchanged_except_new_output_paths': True,
    'native_invocations': 0, 'lean_version_probes': 0, 'controller_imports': 0,
    'controller_launches': 0, 'accepted_dependency_compilations': 0,
    'accepted_dependency_replays': 0, 'output_directory_created': False,
    'fresh_root_repair_lease_required': True,
    'excluded_scopes': ['PositiveTargetLocalControl', 'MiddleArrival six-module gate',
                        'FullSeamExtraction', 'EighteenCharged'],
    'P196': 'UNRESOLVED',
}
write_json(NEW / 'preparation_receipt.json', receipt)
print(json.dumps(receipt, indent=2, sort_keys=True))
