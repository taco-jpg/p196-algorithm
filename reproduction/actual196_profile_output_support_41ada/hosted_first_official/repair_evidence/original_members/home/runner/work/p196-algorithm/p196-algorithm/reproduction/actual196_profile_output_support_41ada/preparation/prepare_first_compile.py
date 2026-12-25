#!/usr/bin/env python3
"""Freeze only the new ProfileOutputSupport compile boundary from accepted bytes."""
import ast
import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_output_support'
PARENT = ROOT / 'profile_rc_least_witness'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
OUT = D / 'compile_preparation'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport'
RC = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport'
SOURCE_SHA = '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9'
RC_SOURCE_SHA = '91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01'
RC_OBJECT_SHA = '76385503c9ba6c86179c1f52acb352ae18d8e4dcba723d5e919ad1c6b76c9117'
REPORT_SHA = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
PARENT_HARNESS_SHA = '7b9b7faae0ceda9f6a20ee457a993e5f2c0a3e7e11994bc1223a32802b82b5da'
PARENT_INPUT_SHA = '8609ace902127296a54ec8a114ed21234cbe33885b2fe14bce40465fa6cd817a'
PARENT_INVENTORY_SHA = 'f2f76573c59a7a4a8add7a424b7197df2b9fa373946a44af6bdc1826152e80c0'
ADDITIVE_INVENTORY_SHA = 'd775db6e9d02377bc8702de8abed720292d6c8448ad592a8c72f60109da0fa9c'
COMPILE_SHA = '8f5fde4588be5a25968b7abe91c455d91f42dee5ba6879094ad0e4d82cbd6f9a'
OFFICIAL_SHA = '5648eca9cd6fb7637c1f700b9e609711f2bee5d0928642c808dbf9560505b622'
INVOCATION_SHA = '3a5a22996bf0b29dd07d2c874d3005fe58f50b15f65f2add3130e5a2e43b1a77'
REVIEW_SHA = 'c7d852899e3e1eae3e031cb2376378b479c2b3784e6d513514113e5402da0a35'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ENDPOINTS = ['canonical_output_subset', 'canonical_output_rows',
 'output_projection_clause_iff', 'projection_rows_of_reverse',
 'guarded_output_reverse', 'output_iff_of_rows', 'supported_output_rows',
 'concrete_profile_output_witness']

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def encoded(data):
    return (json.dumps(data, indent=2) + '\n').encode()

def checked(path, expected):
    data = path.read_bytes()
    need(digest(data) == expected, 'Pinned bytes changed: ' + str(path))
    return data

def imported(text):
    result = []
    for line in text.splitlines():
        if line.startswith('import '):
            result.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    return result

def absolute(name):
    path = pathlib.Path(name)
    return path if path.is_absolute() else ROOT / path

def main():
    need(not OUT.exists(), 'Fresh compile preparation required')
    target = BASE.joinpath(*MODULE.split('.')).with_suffix('.lean')
    need(not target.exists() and not target.with_suffix('.olean').exists(), 'New target must be uninstalled')
    source = checked(D / 'source_packet/ProfileOutputSupport.lean.txt', SOURCE_SHA)
    need(len(source) == 14363 and imported(source.decode()) == [RC], 'Exact new source scope')
    printed = re.findall(r'^#print axioms (\S+)\s*$', source.decode(), re.M)
    need(printed == ENDPOINTS and len(set(ENDPOINTS)) == 8, 'Eight ordered source endpoints')
    review_raw = checked(D / 'source_packet/independent_source_review.json', REVIEW_SHA)
    review = json.loads(review_raw)
    need(review['status'] == 'PASS_PROFILE_OUTPUT_SUPPORT_SOURCE_API_REVIEW' and
         review['source_sha256'] == SOURCE_SHA and review['ordered_endpoints'] == ENDPOINTS, 'Independent source review')
    old_harness = checked(PARENT / 'harness/compile_new_module.py', PARENT_HARNESS_SHA).decode()
    old_input_raw = checked(PARENT / 'harness/execution_inputs.json', PARENT_INPUT_SHA)
    old_input = json.loads(old_input_raw)
    old_inventory_raw = checked(PARENT / 'source_packet/import_inventory.json', PARENT_INVENTORY_SHA)
    old_inventory = json.loads(old_inventory_raw)
    additive_raw = checked(PARENT / 'route_projection_compile_inputs/import_inventory.json', ADDITIVE_INVENTORY_SHA)
    additive = json.loads(additive_raw)
    report_raw = checked(PARENT / 'verification.json', REPORT_SHA)
    report = json.loads(report_raw)
    compile_path = PARENT / 'compile_history/ProfileRcLeastWitness/attempt_0001/receipt.json'
    compile_raw = checked(compile_path, COMPILE_SHA)
    compile_receipt = json.loads(compile_raw)
    official_path = PARENT / 'official_gate/transport_kernel_verification/ProfileRcLeastWitness/attempt_0001/receipt.json'
    official_raw = checked(official_path, OFFICIAL_SHA)
    official = json.loads(official_raw)
    invocation_path = PARENT / 'official_gate/invocations/ProfileRcLeastWitness.json'
    invocation_raw = checked(invocation_path, INVOCATION_SHA)
    invocation = json.loads(invocation_raw)
    need(report['status'] == 'PASS' and report['module_count'] == 1 and report['fresh_kernel_replays'] == 1 and
         report['fresh_endpoint_audits'] == 8 and report['incomplete_modules'] == 0, 'Actual Rc full acceptance')
    need(official['status'] == invocation['status'] == 'PASS' and
         invocation['official_receipt_sha256'] == OFFICIAL_SHA and
         official['source_recompile'] is False and len(official['steps']) == 2 and
         all(row['returncode'] == 0 for row in official['steps']), 'Actual official stages')
    need(compile_receipt['status'] == 'COMPILER_SUCCESS' and compile_receipt['returncode'] == 0 and
         compile_receipt['source_sha256'] == RC_SOURCE_SHA and compile_receipt['object_sha256'] == RC_OBJECT_SHA and
         compile_receipt['protected_inputs_before'] == compile_receipt['protected_inputs_after'], 'Actual Rc strict compile')
    need(invocation['protected_before'] == invocation['protected_after'] == report['protected_inputs'] and
         len(invocation['protected_before']) == 968, 'All original official protections')
    need(len(compile_receipt['protected_inputs_before']) == 237 and len(old_input['protected_files']) == 234,
         'Original compile boundary counts')
    rcrow = report['modules'][0]
    need(rcrow['module'] == RC and rcrow['source_sha256'] == RC_SOURCE_SHA and rcrow['object_sha256'] == RC_OBJECT_SHA and
         rcrow['compile_receipt_sha256'] == COMPILE_SHA and rcrow['official_receipt_sha256'] == OFFICIAL_SHA and
         rcrow['invocation_receipt_sha256'] == INVOCATION_SHA, 'Actual accepted module identity')
    accepted = dict(report['accepted_module_pins'])
    need(len(accepted) == 78 and RC not in accepted, '78 inherited imports')
    accepted[RC] = {'source': RC_SOURCE_SHA, 'object': RC_OBJECT_SHA}
    need(accepted == invocation['expected_closure'], 'Actual accepted 79-module closure')
    rows = additive['modules']
    by_module = {row['module']: row for row in rows}
    old_by_module = {row['module']: row for row in old_inventory['modules']}
    need(len(rows) == len(by_module) == 79 and set(by_module) == set(accepted), 'Additive inventory scope')
    need(len(old_by_module) == 78 and all(by_module[m] == row for m, row in old_by_module.items()),
         'Every prior inventory row remains byte-equivalent as JSON')
    need(additive['rc_acceptance_primary_sha256'] == REPORT_SHA and additive['rc_official_receipt_sha256'] == OFFICIAL_SHA and
         additive['rc_invocation_sha256'] == INVOCATION_SHA, 'Additive accepted provenance')
    for row in rows:
        sp = ROOT / row['source']; op = ROOT / row['object']
        need(not sp.is_symlink() and not op.is_symlink(), 'Regular installed import pair')
        sb = checked(sp, accepted[row['module']]['source']); ob = checked(op, accepted[row['module']]['object'])
        need(len(sb) == row['source_bytes'] and len(ob) == row['object_bytes'] and ob[:5] == b'olean', 'Import size and object')
        need(imported(sb.decode()) == row['direct_p196_imports'], 'Actual direct-import row')
    reached = set(); todo = [RC]
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_module, 'No missing imported module')
        reached.add(name); todo.extend(by_module[name]['direct_p196_imports'])
    need(reached == set(by_module), 'Exact transitive 79 imports; no count-only inference')
    compiler = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
    checker = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
    checked(compiler, COMPILER_SHA); checked(checker, CHECKER_SHA)
    inventory = dict(additive)
    inventory.update(schema='p196-profile-output-support-import-inventory-v1', module=MODULE,
                     direct_imports=[RC], inherited_additive_inventory_sha256=ADDITIVE_INVENTORY_SHA)
    inventory_raw = encoded(inventory)
    endpoints = {'schema': 'p196-profile-output-support-endpoint-plan-v1',
      'status': 'PENDING_FIRST_COMPILE_AND_OFFICIAL_VERIFICATION', 'module': MODULE, 'namespace': NS,
      'module_count': 1, 'endpoint_count': 8, 'endpoints': [NS + '.' + x for x in ENDPOINTS],
      'source': {'path': '../source_packet/ProfileOutputSupport.lean.txt', 'git_blob': '136b55373eed7f722d146795f561cb34aff8aaf2',
                 'sha256': SOURCE_SHA, 'bytes': len(source)}, 'direct_imports': [RC],
      'accepted_dependency_modules': 79, 'prospective_total_module_closure': 80,
      'standard_axiom_allowlist': ['propext', 'Classical.choice', 'Quot.sound'],
      'source_compiles': 0, 'official_replays': 0, 'endpoint_audits': 0, 'old_import_compiles': 0,
      'old_import_replays': 0, 'solver_calls': 0, 'native_queries': 0}
    protected_rows = list(old_input['protected_files'])
    protected = {}
    for row in protected_rows:
        key = str(absolute(row['path'])); expected = row['sha256']
        need(key not in protected or protected[key] == expected, 'Conflicting original protected row')
        protected[key] = expected; checked(pathlib.Path(key), expected)
    for inherited in [compile_receipt['protected_inputs_before'], invocation['protected_before']]:
        for name, expected in inherited.items():
            key = str(absolute(name)); checked(pathlib.Path(key), expected)
            if key in protected:
                need(protected[key] == expected, 'Conflicting inherited expectation')
            else:
                protected[key] = expected; protected_rows.append({'path': key, 'sha256': expected})
    added_paths = [D / 'source_packet/ProfileOutputSupport.lean.txt', D / 'source_packet/independent_source_review.json',
       PARENT / 'verification.json', PARENT / 'harness/compile_new_module.py', PARENT / 'harness/execution_inputs.json',
       PARENT / 'source_packet/import_inventory.json', PARENT / 'route_projection_compile_inputs/import_inventory.json',
       compile_path, official_path, invocation_path, PARENT / 'official_gate/independent_replay_review.json',
       PARENT / 'official_gate/root_execution_review_program.py']
    for path in added_paths:
        key = str(path); expected = digest(path.read_bytes())
        if key in protected:
            need(protected[key] == expected, 'Cannot replace a prior expectation')
        else:
            protected[key] = expected; protected_rows.append({'path': key, 'sha256': expected})
    need(protected_rows[:234] == old_input['protected_files'], 'Original 234 rows unchanged and in order')
    for row in rows:
        need(protected[str(ROOT / row['source'])] == row['source_sha256'] and
             protected[str(ROOT / row['object'])] == row['object_sha256'], 'Every actual imported pair protected')
    inputs = {'schema': 'p196-profile-output-support-compilation-inputs-v1', 'status': 'FROZEN_ACCEPTED_IMPORTS_ONLY',
      'module': MODULE, 'source_sha256': SOURCE_SHA, 'dependency_count': 79, 'complete_closure_count': 80,
      'import_inventory_sha256': digest(inventory_raw), 'primary_dependency_report_sha256': REPORT_SHA,
      'parent_execution_inputs_sha256': PARENT_INPUT_SHA, 'inherited_official_invocation_sha256': INVOCATION_SHA,
      'inherited_compile_protection_entries': 237, 'inherited_official_protection_entries': 968,
      'inherited_first_234_rows_unchanged': True, 'protected_files': protected_rows,
      'old_import_compiles': 0, 'old_import_replays': 0, 'new_target_compile_executed': False}
    inputs_raw = encoded(inputs)
    edits = [
      ('/tmp/p196_profile_rc_least_witness_compile_staging', '/tmp/p196_profile_output_support_compile_staging'),
      ('profile_rc_least_witness/harness/execution_inputs.json', 'profile_output_support/harness/execution_inputs.json'),
      (PARENT_INPUT_SHA, digest(inputs_raw)),
      ('extra["dependency_count"]!=78 or extra["complete_closure_count"]!=79',
       'extra["dependency_count"]!=79 or extra["complete_closure_count"]!=80'),
      (RC, MODULE),
      ('history=ROOT/"profile_rc_least_witness"/"compile_history"/args.group',
       'history=ROOT/"profile_output_support"/"compile_history"/args.group')]
    derived = old_harness; exact_edits = []
    for before, after in edits:
        need(derived.count(before) == 1, 'Unique forward edit: ' + before)
        offset = derived.index(before); derived = derived[:offset] + after + derived[offset+len(before):]
        exact_edits.append({'offset': offset, 'before': before, 'after': after})
    restored = derived
    for edit in reversed(exact_edits):
        k = edit['offset']; after = edit['after']
        need(restored[k:k+len(after)] == after, 'Exact inverse location')
        restored = restored[:k] + edit['before'] + restored[k+len(after):]
    need(restored == old_harness, 'Exact original compiler harness inverse')
    ast.parse(derived)
    plan = {'schema': 'p196-profile-output-support-first-compile-plan-v1',
      'status': 'INERT_PENDING_OPERATIONS_REVIEW_AND_FRESH_TARGET_INSTALLATION',
      'source_packet_commit': '556d091f72c89858e16dbdeda9d85a5da85b2028',
      'module': MODULE, 'module_count': 1, 'endpoint_count': 8, 'source_sha256': SOURCE_SHA,
      'harness_sha256': digest(derived.encode()), 'execution_inputs_sha256': digest(inputs_raw),
      'import_inventory_sha256': digest(inventory_raw), 'source_review_sha256': REVIEW_SHA,
      'parent_harness_sha256': PARENT_HARNESS_SHA, 'parent_execution_inputs_sha256': PARENT_INPUT_SHA,
      'accepted_rc_primary_report_sha256': REPORT_SHA, 'accepted_rc_official_receipt_sha256': OFFICIAL_SHA,
      'accepted_rc_invocation_sha256': INVOCATION_SHA, 'accepted_dependency_modules': 79,
      'prospective_total_module_closure': 80, 'accepted_input_rows': len(protected_rows),
      'original_extra_rows_preserved': 234, 'original_compile_entries_preserved': 237,
      'original_official_entries_preserved': 968,
      'proposed_argv': ['python3', '-B', 'profile_output_support/harness/compile_new_module.py', MODULE,
                       '--group', 'ProfileOutputSupport', '--seconds', '60', '--stack-kib', '262144'],
      'preconditions': ['Independent source/API review PASS', 'Independent exact compile-boundary review PASS',
                        'Exact installed accepted imports and original runtime', 'Fresh target installation with unchanged source'],
      'compiler_sha256': COMPILER_SHA, 'checker_sha256': CHECKER_SHA, 'address_space_limit_bytes': 8*1024**3,
      'first_timeout_seconds': 60, 'maximum_per_attempt_seconds': 1200, 'lean_threads': 1, 'stack_kib': 262144,
      'native_tree': 'anchored_successor_normalization/native/lean',
      'history': 'profile_output_support/compile_history', 'staging': '/tmp/p196_profile_output_support_compile_staging',
      'compiler_calls': 0, 'official_replays': 0, 'old_import_compiles': 0, 'old_import_replays': 0,
      'controls': 0, 'native_queries': 0, 'P196': 'UNRESOLVED'}
    derivation = {'schema': 'p196-profile-output-support-compile-harness-derivation-v1',
      'status': 'EXACT_SIX_EDITS_AND_INVERSE', 'parent_sha256': PARENT_HARNESS_SHA,
      'derived_sha256': digest(derived.encode()), 'edits': exact_edits,
      'inverse_sha256': digest(restored.encode()), 'unchanged_enforcement':
      ['strict warning-as-error', 'single Lean thread', '8 GiB address-space cap', '1200-second upper bound',
       'compiler pin', 'base accepted import pins', 'before/after protections', 'durable staged attempt histories',
       'successful-target refusal', 'object magic and size checks', 'exact installed mirror checks'],
      'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
    files = {'compile_new_module.py': derived.encode(), 'execution_inputs.json': inputs_raw,
      'import_inventory.json': inventory_raw, 'endpoint_plan.json': encoded(endpoints),
      'first_compile_plan.json': encoded(plan), 'source_derivation.json': encoded(derivation),
      'independent_source_review.json': review_raw,
      'history/parent_rc/compile_new_module.py': old_harness.encode(),
      'history/parent_rc/execution_inputs.json': old_input_raw,
      'history/parent_rc/import_inventory.json': old_inventory_raw,
      'history/parent_rc/additive_inventory.json': additive_raw,
      'history/parent_rc/verification.json': report_raw,
      'history/parent_rc/compile_receipt.json': compile_raw,
      'history/parent_rc/official_receipt.json': official_raw,
      'history/parent_rc/invocation.json': invocation_raw,
      'history/parent_rc/protected_map.json': encoded(invocation['protected_before'])}
    manifest = {'schema': 'p196-profile-output-support-first-compile-preparation-v1',
      'status': 'SOURCE_AND_METADATA_PREPARED_ONLY', 'files':
      [{'path': name, 'bytes': len(data), 'sha256': digest(data)} for name, data in sorted(files.items())],
      'authoring_program_sha256': digest(pathlib.Path(__file__).read_bytes()),
      'target_source_sha256': SOURCE_SHA, 'harness_sha256': plan['harness_sha256'],
      'execution_inputs_sha256': digest(inputs_raw), 'plan_sha256': digest(encoded(plan)),
      'exact_harness_edits': 6, 'accepted_imports': 79, 'prospective_closure': 80,
      'protected_rows': len(protected_rows), 'target_installs': 0, 'compiler_calls': 0,
      'checker_calls': 0, 'old_proof_replays': 0, 'controls': 0, 'queries': 0}
    files['source_preparation.json'] = encoded(manifest)
    OUT.mkdir()
    for name, data in sorted(files.items()):
        path = OUT / name; path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(data)
        need(path.read_bytes() == data, 'Prepared bytes readback')
    print(json.dumps({'status': manifest['status'], 'files': len(files),
      'source_sha256': SOURCE_SHA, 'harness_sha256': plan['harness_sha256'],
      'execution_inputs_sha256': digest(inputs_raw), 'plan_sha256': digest(encoded(plan)),
      'inventory_sha256': digest(inventory_raw), 'endpoint_plan_sha256': digest(encoded(endpoints)),
      'source_preparation_sha256': digest(encoded(manifest)), 'protected_rows': len(protected_rows),
      'new_source_installed': False, 'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}))

if __name__ == '__main__':
    main()
