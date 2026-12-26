#!/usr/bin/env python3
"""Render only the source-reviewed same-object plan from exact original evidence."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_existing_pool_key_bridge/compile_repair_0001_checkout'
G = D / 'official_gate'
B = ROOT / 'anchored_successor_normalization/native/lean'
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge'
GROUP = 'ProfileExistingPoolKeyBridge'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool'
SOURCE = '00408812c7e7188ae5c7e647e807d1832ec5cfb66cd2156473cd580a46505079'
OBJECT = 'fbe1a6176d330c5952b6496569240f9df133abf099e298f4469bbcc0b3c9ebbd'
OBJECT_BYTES = 508408
RECEIPT = 'fe843383776608e79935ad67997eb6da7587f7892273b1e99b33525732eea76a'
COMPILED_REPORT = '2705e40d8b0e3e31aa6d7707a3bc2559577d79682c5e4b45cec17af4fbd8a38e'
INPUTS = 'fb64b70fa9d87dfdabe959555015c5702ef7da808ec4792b466b0d88d19a5b5c'
IMPORTS = '6da74694434d5842a309beab9073a25f99cb64ddf417c18cb54fa7fd8c8fe3ff'
ENDPOINTS = 'ea9f19630bdcc055ee0a458e018faee789a2a02c2c1d26e0ac44775e58513d41'
HARNESS = 'c1f60d9f6afdab27e734da1b4c347b8dcb7d62b8c9cc4b61cf035d0b6ea67c99'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
TEMPLATE = '0955b9a23c0b59f1025aa0ad62eb69e1ecb222785636a2b168a09a44a66091ab'
SCOPE = '508b012828b339d34f64d82599e801d9ace7bb0af9eecf7f9a4abc5d7b57501c'
INPUT_INVENTORY = 'f8eefbbda1cded277de0733de1b83e9986a174e57e9d8b0c7f93e914a6e2034b'
PLAN_SEED = '071c737faaddffe5aada8ed113a149933d9cb4cfe8916ed66de2d81421d3ab8f'
ACCEPTANCE_BINDING = '8366c31f6ab8f04147cf722ba0bd48481d0b1762c193b67736eaa79162cc2ef3'
INPUT_COUNT = 2830
ORIGINAL_READY = 'af6cca1aff7d60ab099a578d2c3ce0fc910ade282995570a296dc2b692be2020'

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
    need(inventory['schema'] == 'p196-existing-pool-first-official-frozen-inputs-v1' and
         inventory['original_input_count'] == 2356 and inventory['original_compile_protection_count'] == 2357 and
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
    need(binding['schema'] == 'p196-existing-pool-actual-compile-acceptance-binding-v1' and
         binding['source_commit'] == '5a7e4e9f2c8b2aa18ce66e47f4820d9a247ef3a5' and binding['run_id'] == 51897221114 and
         binding['job_id'] == 160452092340 and binding['attempt'] == 1 and
         binding['custody_commit'] == 'e5d7b0af4d1a337317db4373c289c45c3505fc20' and
         binding['source_sha256'] == SOURCE and binding['object_sha256'] == OBJECT and
         binding['object_bytes'] == OBJECT_BYTES and binding['compile_receipt_sha256'] == RECEIPT and
         binding['accepted_dependencies'] == 86 and binding['closure_modules'] == 87 and
         binding['new_target_compile_ordinal'] == 2 and binding['changed_source_compile_ordinal'] == 1 and
         binding['prior_original_compiler_calls'] == 1 and binding['old_failed_source_recompiled'] is False and
         binding['original_log_and_decoder_closed'] is True and
         binding['original_artifact_acquisitions'] == 0 and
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
    need(sha(source) == SOURCE and source.stat().st_size == 12160 and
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
    need(len(old) == len(inputs['protected_files']) == 2356 and str(source) not in old,
         'Original accepted dependency protection set')
    old[str(source)] = SOURCE
    need(compiled['schema'] == 'p196-owned-new-module-local-compile-v2' and
         compiled['status'] == 'COMPILER_SUCCESS' and type(compiled['returncode']) is int and
         compiled['returncode'] == 0 and compiled['module'] == MOD and
         compiled['source_sha256'] == SOURCE and compiled['object_sha256'] == OBJECT and
         compiled['object_bytes'] == OBJECT_BYTES and compiled['harness_sha256'] == HARNESS and
         compiled['compiler_sha256'] == COMPILER and compiled['compiler_log_sha256'] == sha(log) and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] == old and
         compiled['protected_inputs_unchanged'] is True and len(old) == 2357 and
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
    need(len(rows) == len(pairs) == 86 and imports_inventory['accepted_dependency_modules'] == 86 and
         imports_inventory['prospective_total_module_closure'] == 87 and MOD not in pairs and
         imports(source) == imports_inventory['direct_imports'] == imports_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'],
         'Exact same accepted dependency boundary')
    closure = dict(pairs)
    closure[MOD] = {'source': SOURCE, 'object': OBJECT}
    report_path = D / 'hosted_checkout_compile/compiled_only_report.json'
    need(sha(report_path) == COMPILED_REPORT, 'Original compiled-only report bytes')
    report = load(report_path)
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and report['source_commit'] == '5a7e4e9f2c8b2aa18ce66e47f4820d9a247ef3a5' and
         report['run_id'] == 51897221114 and report['run_attempt'] == 1 and
         report['source_sha256'] == SOURCE and report['object_sha256'] == OBJECT and
         report['object_bytes'] == OBJECT_BYTES and report['compile_receipt_sha256'] == RECEIPT and
         report['complete_closure'] == closure and report['accepted_dependencies'] == 86 and
         report['original_protected_paths'] == 2356 and report['actual_compile_protection_entries'] == 2357 and
         report['new_target_compile_ordinal'] == 2 and report['changed_source_compile_ordinal'] == 1 and
         report['prior_original_compiler_calls'] == 1 and report['old_failed_source_recompiled'] is False and
         report['old_inputs_unchanged'] is True and report['official_replays'] ==
         report['fresh_imported_axiom_audits'] == report['old_import_compiles'] == report['old_proof_replays'] == 0,
         'Actual original compiled-only scope with no previous official replay')
    need(seed['schema'] == 'p196-profile-existing-pool-key-bridge-first-official-plan-v1' and
         seed['source_packet_commit'] == '3da5882e22290c0a8278d1b65a940b43b4104375' and
         seed['source_packet_subdirectory'] == 'reproduction/actual196_profile_existing_pool_key_bridge_41ada/hosted_congruence_repair1_checkout_compile' and
         seed['module_count'] == 1 and seed['endpoint_count'] == 3 and seed['files'] == {} and
         seed['accepted_module_pins'] == pairs and seed['closures'] == {GROUP: closure} and
         seed['accepted_import_module_count'] == 86 and
         seed['independent_compiled_only_review_sha256'] == descriptor['sha256'] and
         len(seed['modules']) == 1, 'Complete source-reviewed plan seed')
    row = seed['modules'][0]
    need(row['name'] == GROUP and row['module'] == MOD and row['namespace'] == NS and
         row['endpoints'] == [name.rsplit('.', 1)[1] for name in endpoint['endpoints']] ==
         ['existing_pool_map', 'physical_clause_is_numeric', 'physical_clause_valid'] and
         row['source'] == str(source.relative_to(ROOT)) and row['source_sha256'] == SOURCE and
         row['object'] == str(obj.relative_to(ROOT)) and row['object_sha256'] == OBJECT and
         row['object_bytes'] == OBJECT_BYTES and row['compile_receipt'] == str(cp.relative_to(ROOT)) and
         row['compile_receipt_sha256'] == RECEIPT and row['compile_log'] == str(log.relative_to(ROOT)) and
         row['compile_log_sha256'] == sha(log) and row['source_snapshot'] == str(snapshot.relative_to(ROOT)) and
         row['compile_harness_sha256'] == HARNESS, 'Exact strict target row')
    ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    need(sha(ready) == ORIGINAL_READY and ready.stat().st_size == 4173 and
         not any((ROOT / path).is_relative_to(D / 'hosted_official_runtime') for path in files),
         'Original READY unchanged and fresh runtime disjoint')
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
    receipt = {'schema': 'p196-profile-existing-pool-key-bridge-plan-freeze-v1',
               'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': seed['source_packet_commit'],
               'source_packet_subdirectory': seed['source_packet_subdirectory'],
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': RECEIPT,
               'modules': 1, 'endpoints': 3, 'accepted_imports': 86, 'closure_modules': 87,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
