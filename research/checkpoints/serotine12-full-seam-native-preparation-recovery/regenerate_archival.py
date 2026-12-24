#!/usr/bin/env python3
"""Recover historical text bytes from exact remote inputs; never run the gate."""
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path

HERE = Path('/workspace/scratch/a43c7950c7f3/recovery-full-seam')
INPUT = HERE / 'input'
OUTPUT = HERE / 'recovered-native-preparation'
ORIGINAL_ROOT = Path('/workspace/scratch/a43c7950c7f3')
ORIGINAL_BASE = ORIGINAL_ROOT / 'lean-work/evidence/PositiveTargetNativeArena64'
ORIGINAL_SOURCE = ORIGINAL_ROOT / 'lean-work/evidence/FullSeamExtraction/source-only'
ORIGINAL_OUTPUT = ORIGINAL_ROOT / 'lean-work/evidence/FullSeamExtraction/native-preparation'
MODULE = 'P196.NeutralNineLeftCharge.FullSeamExtraction'
SOURCE_SHA = '2596b7cb58bc586369261b7f1f3cf115d71183c185b5aa446081ff15613eacc3'
EXPECTED = {
    'direct_controller.py': 'a28aea70a2420130a5fba80eb880df314c6df6ed575186f451ec5c3777009324',
    'plan.json': '458fee9cafc316d10945265fb13b15593fc2e6e0fba07e099d9e3bedab0a9379',
    'dependency_receipt.json': '53d94f71585272ebc97f61939ba9c073142402565d8be49783f1c0e65146a128',
    'preparation_receipt.json': 'c168282549ce38ad8a3e3d8f92b0c7a325e20faf36e69e9a88084936188a220a',
    'preparation.log': 'c168282549ce38ad8a3e3d8f92b0c7a325e20faf36e69e9a88084936188a220a',
    'planned_commands.json': '5d82a795b7fbc42dbee8d62e5eb8c36bcfd46e673ce8d773237d4cb1dc4e1786',
    'controller.patch': 'e51dc572aa7a7875cd7a0dd58198103151f999aa802d97c80b0cc3e98775557f',
}


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def source_pin(relative, original_path, expected):
    data = (INPUT / relative).read_bytes()
    assert sha_bytes(data) == expected, relative
    return {'path': str(original_path), 'sha256': expected, 'bytes': len(data)}


def write_exact(name, text):
    data = text.encode('utf-8')
    assert sha_bytes(data) == EXPECTED[name], (name, sha_bytes(data), EXPECTED[name])
    destination = OUTPUT / name
    if destination.exists():
        assert destination.read_bytes() == data, name
    else:
        destination.write_bytes(data)
    return {'path': str(ORIGINAL_OUTPUT / name), 'sha256': EXPECTED[name], 'bytes': len(data)}


def write_json_exact(name, value):
    return write_exact(name, json.dumps(value, indent=2, sort_keys=True) + '\n')


def replace_once(text, old, new):
    assert text.count(old) == 1, repr(old)
    return text.replace(old, new, 1)


OUTPUT.mkdir(exist_ok=True)
base_controller_pin = source_pin('base/direct_controller.py', ORIGINAL_BASE / 'direct_controller.py',
    'fbfc822bb6b30d119198bd73cdb5e3fdb7efb73ef348826eac500b8072873fc3')
base_plan_pin = source_pin('base/plan.json', ORIGINAL_BASE / 'plan.json',
    '7a2cf0bd74646199f0dcc5698b8f8aedb7e1ef4dc3d5e905f1adbed162328c92')
base_review_pin = source_pin('base/independent-research-map-review.json', ORIGINAL_BASE / 'independent-research-map-review.json',
    '3206995e9a0abd4ca1fa1ace58fffd3952ea0aa03631641e4b56ac9608305ee9')
manifest_pin = source_pin('source-only/manifest.json', ORIGINAL_SOURCE / 'manifest.json',
    '2659d8194cc52526224e2f8a471b76ba5b8a04b796da3bb01d626fccfc29549a')
closure_pin = source_pin('source-only/source-closure.json', ORIGINAL_SOURCE / 'source-closure.json',
    'd84917fed3bf00be4e34ef92bbb1ce7f63e91d987881b171a128d7b5f1ce60b3')
registry_pin = source_pin('source-only/registry-fragment.json', ORIGINAL_SOURCE / 'registry-fragment.json',
    'be13cdaac96ba533fb490796683f0be49df7485344479e36ff85147b3671e5b5')
review_pin = source_pin('source-only/independent-research-map-review.json', ORIGINAL_SOURCE / 'independent-research-map-review.json',
    'c8c0d92d27a39b65f0b29b688692d7c068a13c73de70512ce60e50f2d02b7067')
argument_pin = source_pin('source-only/ARGUMENT.md', ORIGINAL_SOURCE / 'ARGUMENT.md',
    'd5c8d71c85e37b8bdb805606d33eddeb76e12a0b05710dc44cd9cfd79e31541f')
manifest = json.loads((INPUT / 'source-only/manifest.json').read_text())
closure = json.loads((INPUT / 'source-only/source-closure.json').read_text())
base_plan = json.loads((INPUT / 'base/plan.json').read_text())
source_pin_record = source_pin('source-only/FullSeamExtraction.lean.txt', manifest['source'], SOURCE_SHA)
snapshot_pin = source_pin('source-only/FullSeamExtraction.lean.txt', manifest['snapshot'], SOURCE_SHA)
ready_pin = next(copy.deepcopy(r) for r in base_plan['controls']
    if r['path'] == str(ORIGINAL_ROOT / 'lean-work/closure_ready.json'))
assert ready_pin['sha256'] == '686e2d177a5add539bd82ffaf5472f90b7c9b45f55a03df248f14aec391ea41e'

original = (INPUT / 'base/direct_controller.py').read_text()
controller = replace_once(original,
    'Five-target arena64 repair; invoke only after root obtains a fresh repair lease.',
    'One-module FullSeamExtraction gate; invoke only after root obtains a separate live lease.')
controller = replace_once(controller, 'p196-positive-target-direct-receipt-v1', 'p196-full-seam-direct-receipt-v1')
controller = replace_once(controller, 'p196-positive-target-direct-plan-v1', 'p196-full-seam-direct-plan-v1')
controller = replace_once(controller,
    "len(self.plan['accepted']) == 120 and len(self.plan['targets']) == 5",
    "len(self.plan['accepted']) == 94 and len(self.plan['targets']) == 1")
controller = replace_once(controller, 'Reviewed120-accepted/five-target scope differs', 'Reviewed94-accepted/one-target scope differs')
controller = replace_once(controller,
    "sum(len(r['endpoints']) for r in self.plan['targets']) == 11",
    "sum(len(r['endpoints']) for r in self.plan['targets']) == 5")
controller = replace_once(controller, 'Reviewed eleven-endpoint scope differs', 'Reviewed five-endpoint scope differs')
controller = replace_once(controller, 'len(names) == len(set(names)) == 125', 'len(names) == len(set(names)) == 95')
controller = replace_once(controller, "'p196_sources': 125, 'accepted_original_objects': 120,",
                          "'p196_sources': 95, 'accepted_original_objects': 94,")
ast.parse(controller)
controller_pin = write_exact('direct_controller.py', controller)
write_exact('controller.patch', ''.join(difflib.unified_diff(
    original.splitlines(keepends=True), controller.splitlines(keepends=True),
    fromfile=str(ORIGINAL_BASE / 'direct_controller.py'), tofile=str(ORIGINAL_OUTPUT / 'direct_controller.py'))))

accepted = []
bindings = []
base_accepted = {r['module']: r for r in base_plan['accepted']}
for name, row in sorted(closure.items()):
    if name == MODULE:
        continue
    assert row['source_sha256'] == base_accepted[name]['source_sha256']
    assert row['object_sha256'] == base_accepted[name]['object_sha256']
    accepted.append({
        'module': name, 'imports': row['imports'],
        'source_path': row['source'], 'source_relative': name.replace('.', '/') + '.lean',
        'source_sha256': row['source_sha256'], 'object_path': row['object'],
        'object_relative': name.replace('.', '/') + '.olean', 'object_sha256': row['object_sha256'],
    })
    bindings.append({'module': name, 'source_path': row['source'], 'source_sha256': row['source_sha256'],
        'object_path': row['object'], 'object_sha256': row['object_sha256'],
        'parent_receipt_module': name, 'new_compilation': False, 'new_replay': False})
assert len(accepted) == 94
target = {'module': MODULE, 'imports': closure[MODULE]['imports'],
    'source_path': manifest['source'], 'snapshot_path': manifest['snapshot'],
    'source_relative': MODULE.replace('.', '/') + '.lean',
    'object_relative': MODULE.replace('.', '/') + '.olean',
    'source_sha256': SOURCE_SHA, 'endpoints': manifest['endpoints']}
dependency_receipt = {
    'schema': 'p196-full-seam-accepted-dependency-intake-v1',
    'status': 'EXACT_ACCEPTED_INPUT_BINDINGS_CHECKED_NO_NEW_REPLAY',
    'accepted_parent_receipt': ready_pin, 'frozen_source_closure': closure_pin,
    'frozen_source_manifest': manifest_pin, 'module_count': 94, 'modules': bindings,
    'sources_and_objects_rehashed': 188, 'new_compilations': 0, 'new_replays': 0,
    'new_axiom_audits': 0, 'pending_positive_target_dependencies': [], 'target_acceptance_claim': False,
}
dependency_pin = write_json_exact('dependency_receipt.json', dependency_receipt)

selected_controls = []
wanted = {
    '/workspace/scratch/c6668223745c/p196-algorithm/tools/verify.py',
    '/workspace/scratch/c6668223745c/p196-algorithm/tools/lean_source.py',
    str(ORIGINAL_ROOT / 'lean-work/closure_ready.json'),
    '/workspace/scratch/ffba608bf883/native_runtime/NATIVE_RUNTIME_READY.json',
    '/workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json',
}
for item in base_plan['controls']:
    if item['path'] in wanted:
        selected_controls.append(copy.deepcopy(item))
assert {r['path'] for r in selected_controls} == wanted
parser_pin = copy.deepcopy(base_plan['source_parser'])
prepare_script_pin = {'path': str(ORIGINAL_OUTPUT / 'prepare_packet.py'),
    'sha256': '80d7f31e691486921bcd153304a48897b60c84e07fe539bca4836ccee9bd1aa9', 'bytes': 16404}
controls = selected_controls + [parser_pin, base_controller_pin, base_plan_pin, base_review_pin,
    manifest_pin, closure_pin, registry_pin, review_pin, argument_pin, dependency_pin, prepare_script_pin]
runtime = copy.deepcopy(base_plan['runtime'])
plan = {
    'schema': 'p196-full-seam-direct-plan-v1', 'status': 'PREPARED_NO_NATIVE_EXECUTION',
    'scope': 'Separate FullSeamExtraction: exactly one frozen module, five endpoints, and 94 accepted dependency pairs.',
    'queue_allocation': {'slot': None, 'launch_authority': 'Root must obtain a separate live service fence',
                         'service_fence_claimed_by_this_preparation': False},
    'controller_sha256': controller_pin['sha256'],
    'controller_reference_sources': [base_controller_pin, base_review_pin],
    'limits': copy.deepcopy(base_plan['limits']), 'allocator_environment': copy.deepcopy(base_plan['allocator_environment']),
    'allowed_axioms': copy.deepcopy(base_plan['allowed_axioms']), 'runtime': runtime,
    'source_parser': copy.deepcopy(base_plan['source_parser']), 'accepted': accepted, 'targets': [target],
    'controls': controls, 'output_parent': str(ORIGINAL_OUTPUT / 'runs'),
    'accepted_dependency_receipt': dependency_pin, 'source_semantic_review': review_pin,
    'frozen_source_manifest': manifest_pin, 'accepted_dependency_compilations': 0,
    'accepted_dependency_replays': 0, 'accepted_pair_staging': base_plan['accepted_pair_staging'],
    'all_P196_imports_already_accepted': True, 'pending_positive_target_dependencies': [],
    'native_commands_run_during_preparation': [],
}
plan_pin = write_json_exact('plan.json', plan)

output = ORIGINAL_OUTPUT / 'runs/attempt01'
directory = output / 'targets/00_FullSeamExtraction'
audit_text = 'import ' + MODULE + '\n' + ''.join('#print axioms ' + e + '\n' for e in target['endpoints'])
commands = {
    'status': 'EXACT_PLANNED_ARGUMENTS_NOT_EXECUTED_SEPARATE_LEASE_REQUIRED',
    'output_directory_if_launched': str(output), 'plan_sha256': plan_pin['sha256'],
    'controller_sha256': plan['controller_sha256'], 'allocator_environment': plan['allocator_environment'],
    'root_launch_arguments': ['python3', str(ORIGINAL_OUTPUT / 'direct_controller.py'), '--plan', str(ORIGINAL_OUTPUT / 'plan.json'),
        '--plan-sha256', plan_pin['sha256'], '--output', str(output), '--cpu', 'CPU_FROM_SEPARATE_ROOT_LEASE',
        '--ticket', 'ROOT_CONFIRMED_SEPARATE_FULL_SEAM_SERVICE_FENCE_REFERENCE'],
    'module_commands': [{'module': MODULE, 'source_sha256': SOURCE_SHA, 'cwd': str(output / 'lean'),
        'commands': [
            {'stage': 'strict_compile', 'argv': [runtime['lean'], '-j1', '-DwarningAsError=true', '-o',
                target['object_relative'], target['source_relative']], 'log': str(directory / 'strict.log')},
            {'stage': 'official_same_object_replay', 'argv': [runtime['checker'], '-v', MODULE], 'log': str(directory / 'replay.log')},
            {'stage': 'imported_endpoint_axiom_audit', 'argv': [runtime['lean'], '-j1', '-DwarningAsError=true',
                str(directory / 'Audit.lean')], 'log': str(directory / 'audit.log'), 'audit_source': audit_text},
        ]}],
    'native_commands_run': [], 'preparation_grants_no_launch': True,
}
write_json_exact('planned_commands.json', commands)

receipt = {
    'schema': 'p196-full-seam-static-preparation-v1', 'status': 'STATIC_PREPARATION_PASSED_NOT_EXECUTED',
    'controller': controller_pin, 'plan': plan_pin, 'reference_controller': base_controller_pin,
    'source': source_pin_record, 'snapshot': snapshot_pin, 'source_review': review_pin,
    'dependency_receipt': dependency_pin, 'accepted_dependency_pair_count': 94,
    'new_module_count': 1, 'endpoint_count': 5,
    'changed_controller_methods_only_inventory_schema_or_counts': ['__init__', 'check_integrity', 'setup', 'validate_scope'],
    'unchanged_native_gate_allocator_limits_replay_audit_failure_methods': True,
    'unchanged_top_level_functions_and_constants': True, 'source_import_closure_complete': True,
    'source_lexical_checks_passed': True, 'pending_positive_target_dependencies': [],
    'resource_limits': plan['limits'], 'allocator_environment': plan['allocator_environment'],
    'controls_hashed': len(controls), 'runtime_files_hashed': len(runtime['hashed_files']),
    'original_arena64_controller_and_plan_unchanged': True, 'frozen_full_seam_source_unchanged': True,
    'native_output_parent_created': False, 'native_invocations': 0, 'compiler_version_probes': 0,
    'controller_imports_or_launches': 0, 'accepted_dependency_compilations': 0,
    'accepted_dependency_replays': 0, 'separate_root_live_lease_required': True, 'P196': 'UNRESOLVED',
}
write_json_exact('preparation_receipt.json', receipt)
write_json_exact('preparation.log', receipt)
recovery = {
    'schema': 'p196-full-seam-text-recovery-v1',
    'status': 'HISTORICAL_BYTES_RECONSTRUCTED_AND_EXACT_HASH_MATCHED',
    'basis': ['Published exact remote inputs', 'Complete previously authored preparation logic',
              'Recorded pre-reset artifact SHA-256 values and actual static execution output'],
    'files': [{'path': name, 'sha256': expected, 'bytes': (OUTPUT / name).stat().st_size}
              for name, expected in EXPECTED.items()],
    'old_dependency_objects_or_runtime_restored': False,
    'accepted_dependency_files_rehashed_on_new_host': 0,
    'historical_receipts_are_not_new_host_verification': True,
    'original_preparation_script': dict(prepare_script_pin, recovery_status='TEXT_RECOVERY_PENDING'),
    'native_invocations': 0, 'proof_acceptance_claim': False,
    'gate_launch_allowed_by_recovery': False, 'P196': 'UNRESOLVED',
}
(HERE / 'archival_recovery_receipt.json').write_text(json.dumps(recovery, indent=2, sort_keys=True) + '\n')
print(json.dumps(recovery, indent=2, sort_keys=True))
