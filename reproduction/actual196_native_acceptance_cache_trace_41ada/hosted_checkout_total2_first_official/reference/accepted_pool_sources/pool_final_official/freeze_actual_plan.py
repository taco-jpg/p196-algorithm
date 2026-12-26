#!/usr/bin/env python3
"""Render only the source-reviewed same-object plan from exact original evidence."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'native_lookup_pool_transport/first_compile'
G = D / 'official_gate'
B = ROOT / 'anchored_successor_normalization/native/lean'
MOD = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'
GROUP = 'NativeLookupPoolTransport'
NS = 'Agent104.DFASafety.NativeCNF.NativeLookupPoolTransport'
SOURCE = 'bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959'
OBJECT = '4a02d14ad7d4ba74058727fc88ee9137b5ff53bdeb6bfbf97da23bd03689e4f4'
OBJECT_BYTES = 241712
RECEIPT = '9687b1b9bf2f420ff84daa2191f43be545b31b1740912e9448c3a55339507916'
COMPILED_REPORT = 'e84a7b52a0402372d11ea55602dd325d3c008df648e8df9643eb0ae2ec059585'
INPUTS = '8fbd194f7144745f5eb92b2c9059a12cd5c6633ea87146c36aa8087e95fa57cd'
IMPORTS = 'cc6ddf76f3f224f871f98031e1fb9d8becb6c34e1fedc31edf1c2c24e6ee5d86'
ENDPOINTS = '6ef3fd2ad02230f38aded9179efd70b57e942a481e44654ff51800c7b8c8b9bd'
HARNESS = 'ac4091b8b053fee771a58be7e532e6ef590129c6be008c736ba33b7d36491992'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
TEMPLATE = '0fba48edc20f75ba7e0a5449ae34dbe85be2cb85ee71a0ef922347951318ed10'
SCOPE = '9ccccc0d6e131c565ac3ad2aaa00990da8c0e1dd2593f582205c53fc9eb34423'
INPUT_INVENTORY = '65011f198a86821ed896b191c843c650bce25e2b50b0616b3572afb9680da6b6'
PLAN_SEED = '7d8286816e7668196b34e15ca2a51e0484de7347ecdcea14c56b34f0c3664b85'
ACCEPTANCE_BINDING = '390bb03123afab02cf4740590a2028e2556788634676c494c38b14d13cea8d72'
INPUT_COUNT = 336
ORIGINAL_READY = 'f0e211f365c02391b6a0a1fbe91409687471303d965227e4c3c73cef87932299'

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
    need(inventory['schema'] == 'p196-native-lookup-pool-transport-first-official-frozen-inputs-v1' and
         inventory['original_input_count'] == 86 and inventory['original_compile_protection_count'] == 87 and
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
    need(binding['schema'] == 'p196-native-lookup-pool-transport-actual-compile-acceptance-binding-v1' and
         binding['source_commit'] == '9281f37f24b5cae0acf6eb85498e0a538081f7fa' and binding['run_id'] == 51992606450 and
         binding['job_id'] == 160754092753 and binding['attempt'] == 1 and
         binding['custody_commit'] == 'a7d93e45e73e49ad7c26c3d1abe5a579483975b2' and
         binding['source_sha256'] == SOURCE and binding['object_sha256'] == OBJECT and
         binding['object_bytes'] == OBJECT_BYTES and binding['compile_receipt_sha256'] == RECEIPT and
         binding['accepted_dependencies'] == 32 and binding['closure_modules'] == 33 and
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
    root_accepted = binding['root_adoption']
    need(type(root_accepted) is dict and
         root_accepted['commit'] == seed['root_compiled_only_adoption_commit'],
         'Exact current Root strict adoption is required separately')
    root_descriptor = root_accepted['descriptor']
    root_path = ROOT / root_descriptor['path']
    need(root_descriptor['path'] in files and files[root_descriptor['path']] ==
         {'sha256': root_descriptor['sha256'], 'bytes': root_descriptor['bytes']} and
         sha(root_path) == root_descriptor['sha256'] ==
         seed['root_compiled_only_adoption_sha256'],
         'Exact protected Root strict adoption bytes')
    root_review = load(root_path)
    need(type(root_accepted['assertions']) is list and len(root_accepted['assertions']) >= 5,
         'Explicit current Root adoption selectors')
    for assertion in root_accepted['assertions']:
        need(type(assertion) is dict and set(assertion) == {'path', 'equals'} and
             type(assertion['path']) is list and assertion['path'],
             'Bounded Root metadata selector')
        value = root_review
        for key in assertion['path']:
            need(type(key) in (str, int), 'Literal Root JSON selector only')
            value = value[key]
        need(value == assertion['equals'], 'Current Root adoption selector agrees')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    cp = D / 'compile_history' / GROUP / 'attempt_0001/receipt.json'
    log = cp.parent / 'compiler.log'
    snapshot = cp.parent / 'source.lean.snapshot'
    need(sha(source) == SOURCE and source.stat().st_size == 6763 and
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
    need(len(old) == len(inputs['protected_files']) == 86 and str(source) not in old,
         'Original accepted dependency protection set')
    old[str(source)] = SOURCE
    need(compiled['schema'] == 'p196-owned-new-module-local-compile-v2' and
         compiled['status'] == 'COMPILER_SUCCESS' and type(compiled['returncode']) is int and
         compiled['returncode'] == 0 and compiled['module'] == MOD and
         compiled['source_sha256'] == SOURCE and compiled['object_sha256'] == OBJECT and
         compiled['object_bytes'] == OBJECT_BYTES and compiled['harness_sha256'] == HARNESS and
         compiled['compiler_sha256'] == COMPILER and compiled['compiler_log_sha256'] == sha(log) and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] == old and
         compiled['protected_inputs_unchanged'] is True and len(old) == 87 and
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
    need(len(rows) == len(pairs) == 32 and imports_inventory['accepted_dependency_modules'] == 32 and
         imports_inventory['prospective_total_module_closure'] == 33 and MOD not in pairs and
         imports(source) == imports_inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture'],
         'Exact same accepted dependency boundary')
    closure = dict(pairs)
    closure[MOD] = {'source': SOURCE, 'object': OBJECT}
    report_path = D / 'hosted_first_compile/compiled_only_report.json'
    need(sha(report_path) == COMPILED_REPORT, 'Original compiled-only report bytes')
    report = load(report_path)
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and report['source_commit'] == '9281f37f24b5cae0acf6eb85498e0a538081f7fa' and
         report['run_id'] == 51992606450 and report['run_attempt'] == 1 and
         report['source_sha256'] == SOURCE and report['object_sha256'] == OBJECT and
         report['object_bytes'] == OBJECT_BYTES and report['compile_receipt_sha256'] == RECEIPT and
         report['complete_closure'] == closure and report['accepted_dependencies'] == 32 and
         report['original_protected_paths'] == 86 and report['actual_compile_protection_entries'] == 87 and
         report['old_inputs_unchanged'] is True and report['official_replays'] ==
         report['fresh_imported_axiom_audits'] == report['old_import_compiles'] == report['old_proof_replays'] == 0,
         'Actual original compiled-only scope with no previous official replay')
    need(seed['schema'] == 'p196-native-lookup-pool-transport-first-official-plan-v1' and
         seed['source_packet_commit'] == '554196349626211149060ca0abae6de022fc4bea' and
         seed['source_packet_subdirectory'] == 'reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_compile' and
         seed['module_count'] == 1 and seed['endpoint_count'] == 4 and seed['files'] == {} and
         seed['accepted_module_pins'] == pairs and seed['closures'] == {GROUP: closure} and
         seed['accepted_import_module_count'] == 32 and
         seed['independent_compiled_only_review_sha256'] == descriptor['sha256'] and
         len(seed['modules']) == 1, 'Complete source-reviewed plan seed')
    row = seed['modules'][0]
    need(row['name'] == GROUP and row['module'] == MOD and row['namespace'] == NS and
         row['endpoints'] == ["checkCapture_pool_congr","checked_prefix_capture_transport","checked_acceptance_capture_transport","checked_acceptance_same_assignment_transport"] and
         [NS + '.' + name for name in row['endpoints']] == endpoint['endpoints'] and
         endpoint['module'] == MOD and endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 4 and
         row['source'] == str(source.relative_to(ROOT)) and row['source_sha256'] == SOURCE and
         row['object'] == str(obj.relative_to(ROOT)) and row['object_sha256'] == OBJECT and
         row['object_bytes'] == OBJECT_BYTES and row['compile_receipt'] == str(cp.relative_to(ROOT)) and
         row['compile_receipt_sha256'] == RECEIPT and row['compile_log'] == str(log.relative_to(ROOT)) and
         row['compile_log_sha256'] == sha(log) and row['source_snapshot'] == str(snapshot.relative_to(ROOT)) and
         row['compile_harness_sha256'] == HARNESS, 'Exact strict target row')
    ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    need(sha(ready) == ORIGINAL_READY and ready.stat().st_size == 3983 and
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
    receipt = {'schema': 'p196-native-lookup-pool-transport-plan-freeze-v1',
               'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': seed['source_packet_commit'],
               'source_packet_subdirectory': seed['source_packet_subdirectory'],
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': RECEIPT,
               'modules': 1, 'endpoints': 4, 'accepted_imports': 32, 'closure_modules': 33,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
