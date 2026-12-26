#!/usr/bin/env python3
"""Render only the source-reviewed same-object plan from exact original evidence."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_original_pool_assignment/first_compile'
G = D / 'official_gate'
B = ROOT / 'anchored_successor_normalization/native/lean'
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalPoolAssignment'
GROUP = 'ProfileOriginalPoolAssignment'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment'
SOURCE = 'ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599'
OBJECT = '0b7a649f88a6517c0b5943bcb821255d8d18eac646c738a19275f58bd8218bbe'
OBJECT_BYTES = 190568
RECEIPT = '71232e41e0f529b4684cfceaca2e9fe34f0267adc230a933461c71de0f6fde08'
COMPILED_REPORT = '65483508bf45b133a2c3882df0377a9f40503eac91eefe15a48d65b8008a60c7'
INPUTS = '3d8bc212e567ffb670703e7987c3d96c4b3ebe3f49e670aedf38681280d518e0'
IMPORTS = '65a982bb55ea89fa564c5da0567f3f8a17dd403378d1a5b8fdb99cf3a6a12ec7'
ENDPOINTS = '5d4a16f8a1c8722b13d0144eb440656013cd3c92cfedfa96c54fa4fd0f0984eb'
HARNESS = '2233d9fc2cbaede9e46ded978c7f22caca0d5ffed517bd687cd241d57799d25e'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
TEMPLATE = 'cc2e03a5872d4741e49b628006c1838150d913d122472341add31d7487ecbbac'
SCOPE = '6d8dcd748828e0e2e753d20fb5ec9ebd879f47460fdf1185b8cfec4f914e9ea1'
INPUT_INVENTORY = '63fb0fb01bd3da03bc7eba56e0f37eab5197f9fb723513a14a42ac1f12a0e870'
PLAN_SEED = 'a14e9f249cbcb2c413961886b44006b5bbb5c453d31d90bb85f7c5f47d622c53'
ACCEPTANCE_BINDING = 'a81ad5606c4db62af5d08e2b7de2baeacdcc267a7654374966dbb060ba7d9c35'
INPUT_COUNT = 3291
ORIGINAL_READY = None  # This target READY body was not among the seven recovered originals.

def need(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def dumped(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(raw)


def imports(path):
    result = []
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            result.extend(x for x in line[7:].split() if x.startswith('P196.'))
    return result


def main():
    need(not any((G / name).exists() for name in
                 ('plan.json', 'run_first_replay.py', 'freeze_receipt.json', 'invocations',
                  'transport_kernel_verification')),
         'Fresh first-official metadata and proof destinations')
    inventory_path, seed_path = G / 'frozen_inputs.json', G / 'plan_seed.json'
    binding_path = G / 'actual_compile_acceptance.json'
    need(sha(inventory_path) == INPUT_INVENTORY and sha(seed_path) == PLAN_SEED and
         sha(binding_path) == ACCEPTANCE_BINDING, 'Exact source-reviewed metadata inputs')
    inventory, seed, binding = load(inventory_path), load(seed_path), load(binding_path)
    need(inventory['schema'] == 'p196-profile-original-pool-assignment-first-official-frozen-inputs-v1' and
         inventory['original_input_count'] == 2853 and inventory['original_compile_protection_count'] == 2854 and
         inventory['source_sha256'] == SOURCE and inventory['object_sha256'] == OBJECT and
         type(inventory['files']) is list and len(inventory['files']) == INPUT_COUNT,
         'Complete explicit original and new immutable input inventory')
    files = {}
    for entry in inventory['files']:
        need(type(entry) is dict and set(entry) == {'path', 'sha256', 'bytes'} and
             type(entry['path']) is str and type(entry['bytes']) is int and entry['bytes'] >= 0 and
             re.fullmatch('[0-9a-f]{64}', entry['sha256']) is not None,
             'Exact file descriptor')
        rel = Path(entry['path'])
        need(not rel.is_absolute() and rel.parts and '..' not in rel.parts and
             '\\' not in entry['path'] and rel.as_posix() == entry['path'] and
             entry['path'] not in files, 'Canonical unique relative input path')
        path = ROOT / rel
        need(path.is_file() and not path.is_symlink() and
             path.stat().st_size == entry['bytes'] and sha(path) == entry['sha256'],
             'Exact preserved input bytes')
        files[entry['path']] = {'sha256': entry['sha256'], 'bytes': entry['bytes']}
    for path in (inventory_path, Path(__file__)):
        relative = str(path.relative_to(ROOT))
        need(relative not in files and path.is_file() and not path.is_symlink(),
             'Two explicit self-description inputs')
        files[relative] = {'sha256': sha(path), 'bytes': path.stat().st_size}
    need(binding['schema'] == 'p196-profile-original-pool-assignment-actual-compile-acceptance-binding-v1' and
         binding['source_commit'] == '86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6' and binding['run_id'] == 51920499791 and
         binding['job_id'] == 160526351542 and binding['attempt'] == 1 and
         binding['custody_commit'] == '8f8e70fcbcf6b8cd9b9780aac45da51b89256ae4' and
         binding['source_sha256'] == SOURCE and binding['object_sha256'] == OBJECT and
         binding['object_bytes'] == OBJECT_BYTES and binding['compile_receipt_sha256'] == RECEIPT and
         binding['accepted_dependencies'] == 89 and binding['closure_modules'] == 90 and
         binding['original_log_attempt_closed'] is True and
         binding['original_log_outcome'] == 'UNKNOWN_NO_BYTES_RETURNED' and
         binding['original_log_requests'] == 1 and binding['original_log_retries'] == 0 and
         binding['original_decoder_invocations'] == 0 and binding['original_artifact_acquisitions'] == 1 and
         binding['recovery_intake_closed'] is True and binding['recovery_log_requests'] == 1 and
         binding['recovery_decoder_invocations'] == 1 and binding['recovery_selected_original_members'] == 7 and
         binding['recovery_source'] == 'fedb8329a24355ddd350b16f301692c055e9c1f1' and
         binding['recovery_run'] == 51923552237 and binding['recovery_job'] == 160536255589 and
         type(binding['independent_acceptance']) is dict,
         'Actual independently accepted original strict evidence required')
    accepted = binding['independent_acceptance']
    descriptor = accepted['descriptor']
    path = ROOT / descriptor['path']
    need(descriptor['path'] in files and files[descriptor['path']] ==
         {'sha256': descriptor['sha256'], 'bytes': descriptor['bytes']} and
         sha(path) == descriptor['sha256'], 'Exact independent acceptance bytes')
    review = load(path)
    need(type(accepted['assertions']) is list and len(accepted['assertions']) >= 5,
         'Explicit independently reviewed acceptance selectors')
    for assertion in accepted['assertions']:
        need(type(assertion) is dict and set(assertion) == {'path', 'equals'} and
             type(assertion['path']) is list and assertion['path'],
             'Bounded metadata selector')
        value = review
        for key in assertion['path']:
            need(type(key) in (str, int), 'Literal JSON selector only')
            value = value[key]
        need(value == assertion['equals'], 'Original acceptance selector agrees')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    cp = D / 'compile_history' / GROUP / 'attempt_0001/receipt.json'
    log = cp.parent / 'compiler.log'
    snapshot = cp.parent / 'source.lean.snapshot'
    need(sha(source) == SOURCE and source.stat().st_size == 7758 and
         sha(obj) == OBJECT and obj.stat().st_size == OBJECT_BYTES and
         obj.open('rb').read(5) == b'olean' and sha(cp) == RECEIPT and sha(snapshot) == SOURCE,
         'Exact original target source snapshot object and receipt')
    compiled = load(cp)
    original_inputs = D / 'harness/execution_inputs.json'
    import_path = D / 'harness/import_inventory.json'
    endpoint_path = D / 'harness/endpoint_plan.json'
    need(sha(original_inputs) == INPUTS and sha(import_path) == IMPORTS and
         sha(endpoint_path) == ENDPOINTS and sha(D / 'harness/compile_new_module.py') == HARNESS,
         'Original strict preparation bytes')
    inputs, imports_inventory, endpoint = load(original_inputs), load(import_path), load(endpoint_path)
    old = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(old) == len(inputs['protected_files']) == 2853 and str(source) not in old,
         'Original accepted dependency protection set')
    old[str(source)] = SOURCE
    need(compiled['schema'] == 'p196-owned-new-module-local-compile-v2' and
         compiled['status'] == 'COMPILER_SUCCESS' and type(compiled['returncode']) is int and
         compiled['returncode'] == 0 and compiled['module'] == MOD and
         compiled['source_sha256'] == SOURCE and compiled['object_sha256'] == OBJECT and
         compiled['object_bytes'] == OBJECT_BYTES and compiled['harness_sha256'] == HARNESS and
         compiled['compiler_sha256'] == COMPILER and compiled['compiler_log_sha256'] == sha(log) and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] == old and
         compiled['protected_inputs_unchanged'] is True and len(old) == 2854 and
         compiled['official_replay'] is False and compiled['old_import_build'] is False and
         compiled['timeout_seconds'] == 60 and compiled['virtual_memory_limit_bytes'] == 8589934592,
         'Genuine strict original output, never recompiled')
    for name, pin in old.items():
        path = Path(name)
        need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts and
             files[str(path.relative_to(ROOT))]['sha256'] == pin,
             'Every original compile input retains exact protection')
    rows = imports_inventory['modules']
    pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']} for row in rows}
    need(len(rows) == len(pairs) == 89 and imports_inventory['accepted_dependency_modules'] == 89 and
         imports_inventory['prospective_total_module_closure'] == 90 and MOD not in pairs and
         imports(source) == imports_inventory['direct_p196_imports'] ==
         ["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge","P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"],
         'Exact same accepted dependency boundary')
    closure = dict(pairs)
    closure[MOD] = {'source': SOURCE, 'object': OBJECT}
    report_path = D / 'hosted_first_compile/compiled_only_report.json'
    need(sha(report_path) == COMPILED_REPORT, 'Original compiled-only report bytes')
    report = load(report_path)
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and report['source_commit'] == '86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6' and
         report['run_id'] == 51920499791 and report['run_attempt'] == 1 and
         report['source_sha256'] == SOURCE and report['object_sha256'] == OBJECT and
         report['object_bytes'] == OBJECT_BYTES and report['compile_receipt_sha256'] == RECEIPT and
         report['complete_closure'] == closure and report['accepted_dependencies'] == 89 and
         report['original_protected_paths'] == 2853 and report['actual_compile_protection_entries'] == 2854 and
         report['old_inputs_unchanged'] is True and report['official_replays'] ==
         report['fresh_imported_axiom_audits'] == report['old_import_compiles'] == report['old_proof_replays'] == 0,
         'Actual original compiled-only scope with no previous official replay')
    need(seed['schema'] == 'p196-profile-original-pool-assignment-first-official-plan-v1' and
         seed['source_packet_commit'] == '69fefb2506bcd12871b6c31411bb77f4ba9cc3dd' and
         seed['source_packet_subdirectory'] == 'reproduction/actual196_profile_original_pool_assignment_41ada/hosted_first_compile' and
         seed['module_count'] == 1 and seed['endpoint_count'] == 2 and seed['files'] == {} and
         seed['accepted_module_pins'] == pairs and seed['closures'] == {GROUP: closure} and
         seed['accepted_import_module_count'] == 89 and
         seed['independent_compiled_only_review_sha256'] == descriptor['sha256'] and
         len(seed['modules']) == 1, 'Complete source-reviewed plan seed')
    row = seed['modules'][0]
    need(row['name'] == GROUP and row['module'] == MOD and row['namespace'] == NS and
         row['endpoints'] == ["original_assignment_interprets_pool","direct_rows_original_cnf_and_checked_cuts"] and
         [NS + '.' + name for name in row['endpoints']] == endpoint['qualified_endpoints'] and
         endpoint['module'] == MOD and endpoint['module_count'] == 1 and endpoint['endpoint_count'] == 2 and
         row['source'] == str(source.relative_to(ROOT)) and row['source_sha256'] == SOURCE and
         row['object'] == str(obj.relative_to(ROOT)) and row['object_sha256'] == OBJECT and
         row['object_bytes'] == OBJECT_BYTES and row['compile_receipt'] == str(cp.relative_to(ROOT)) and
         row['compile_receipt_sha256'] == RECEIPT and row['compile_log'] == str(log.relative_to(ROOT)) and
         row['compile_log_sha256'] == sha(log) and row['source_snapshot'] == str(snapshot.relative_to(ROOT)) and
         row['compile_harness_sha256'] == HARNESS, 'Exact strict target row')
    ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    need(binding['original_target_ready_recovered'] is False and
         binding['original_target_ready_in_compile_map'] is False and
         binding['original_target_ready_sha256'] is ORIGINAL_READY is None and
         str(ready) not in old, 'Unrecovered target READY is not invented or added to the original compile map')
    ready_rows = binding['preserved_inherited_runtime_ready']
    expected_ready = [entry for entry in inputs['protected_files']
                      if entry['path'].endswith('/NATIVE_RUNTIME_READY.json')]
    need(ready_rows == expected_ready and len(ready_rows) == 7, 'Every genuinely protected inherited READY retained')
    for entry in ready_rows:
        path = Path(entry['path'])
        need(path.is_relative_to(ROOT) and files[str(path.relative_to(ROOT))] ==
             {'sha256': entry['sha256'], 'bytes': entry['bytes']} and
             sha(path) == entry['sha256'] and path.stat().st_size == entry['bytes'],
             'Exact inherited READY bytes')
    need(not any((ROOT / path).is_relative_to(D / 'hosted_official_runtime') for path in files),
         'Fresh official runtime is disjoint from every original protection')
    template_path, scope_path, helper_path = G / 'run_first_replay.py.template', G / 'source_scope.py.inc', G / 'replay_owned_module.py'
    need(sha(template_path) == TEMPLATE and sha(scope_path) == SCOPE and sha(helper_path) == HELPER,
         'Reviewed wrapper scope and unchanged proof helper')
    template = template_path.read_text()
    need(template.count(scope_path.read_text()) == 1 and template.count('__ACTUAL_PLAN_SHA__') == 1,
         'Exact reviewed scope and one actual plan slot')
    plan = dict(seed)
    plan['files'] = dict(sorted(files.items()))
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for name, pin in files.items():
        need(sha(ROOT / name) == pin['sha256'] and (ROOT / name).stat().st_size == pin['bytes'],
             'Metadata preparation changed no protected input')
    receipt = {'schema': 'p196-profile-original-pool-assignment-plan-freeze-v1',
               'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': seed['source_packet_commit'],
               'source_packet_subdirectory': seed['source_packet_subdirectory'],
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': RECEIPT,
               'modules': 1, 'endpoints': 2, 'accepted_imports': 89, 'closure_modules': 90,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
