#!/usr/bin/env python3
"""Freeze actual ProfileCompactNativeWitness compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_compact_native_witness/compile_repair_0001'
RC = ROOT / 'profile_rc_least_witness'
INTAKE = D / 'original_compile_evidence'
REVERSE = ROOT / 'collector_reverse_correspondence'
PROFILE = ROOT / 'inactive_tail_concrete_witness'
NATIVE = ROOT / 'inactive_tail_canonicalization/native_witness'
G = D / 'official_gate'
OLD = ROOT / 'inactive_tail_canonicalization'
BRIDGE_ROOT = ROOT / 'anchored_reachable_constructor'
REACH = ROOT / 'anchored_reachable_normalization'
A = ROOT / 'anchored_successor_normalization'
B = A / 'native/lean'
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness'
SOURCE = '23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1'
OBJECT = '26a41d2cc45e942f04b27bec13f9a8114bae2a5fc9ef5874cb418d8a21e6eebd'
OBJECT_BYTES = 181376
COMP = '2e8ccc5e5708f41efcfee3f4507ff2539b386257dd803f298876a7ba05cce757'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = 'f3fa83114f52ffa8bdec38d800eb44f6c2d4f4913bbb495d437c7c45df1ea9b1'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '763448b646e657c41a57c6f9484752864c03e03e9c0ec6de3864def582226ccd'
INV = '9df58ba89ab1acebc3c1ff68bde5739ea4dab6772479948c6624ef10703fe2ce'
HARNESS = 'b232e7901565da91186f8f43494a391703ebbcd9c377d79d9ad4ffa73e5f8781'
TEMPLATE = 'ebc8ea3fecb3e378db4b383e31423429502c1687aa7662fa57bfc755c15dbc81'
SCOPE = '4d1ea8155dc6204688078d5b9bf1d635155571965522c09d89987d780f6555eb'
COMMIT = 'd01cb3cc30b27664bd79c54db104a5d210cd3f5c'
SUBDIR = 'reproduction/actual196_profile_compact_native_witness_41ada/hosted_compile_repair_0001'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '763448b646e657c41a57c6f9484752864c03e03e9c0ec6de3864def582226ccd'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = 'e6f04b55fd0bbff4f705ac7ea3f9a40f26ae3ee26bc80a9f607bb6174f2db5dc'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '5772ae4061bf671792cec1041324fbe4a16747e9b3794d6ae7c26cf02790fc66'
EVIDENCE_MANIFEST = '86f9943ca5cb504bcf568060c8edee8879c43cb82ea73bc5726ae0e7b9dc48d6'
ROOT_CHECKS = 'ef2f19d259e12229657a0ebac298b193bd46204f4479fd394285db16b6203b12'
DIAGNOSTIC_INVENTORY = '88f4eaa33dcf55a822e9d3a178a54bd8b2e78c2dde6aa466f795a3d998007908'
ORIGINAL_STDOUT = '15f6a41f3d247d87ed6d1392c4a7b89dc6cfab9ccee9304903480916838bc250'
COMPILED_REVIEW = '0e0cc577a2d4650057b7fa5e9313df06fb22047ba7eddd0138e78040c324c347'
SCOPE_REVIEW = '92b4deea5e4e3d6ed359ed3bad0e4fce6c1133d62543cfb9ee58bfdbc5f7d1d7'
PARENT_TEMPLATE = '1586d953f2b16fe194d2079be25d9a4b6b3d0cb7073eeea244b63d6b4b0f5529'
ORIGINAL_RUNTIME_READY = '061897abb010a9d730623d1cf4f1883c5aa8791a092dcf602702dfdcc830f0e4'
SCOPE_MANIFEST = 'e152b1242be49a1a447026ef5f65248b48250ad2772e2d1ff4c1f5dd07168d27'
INPUTS = '84c0fd3835ced521cd94032cf477b5bc0ec543e420c8237a6ff936016b886465'
PHASE_MANIFEST = '56cff2ba0bb1da6de6f2c72b05c0afbfcbd3cdfc39658fd0d71a9c9f85ccf49f'
STRICT_PEER = 'e1c6932671fb648c964626cce0fc0eceaab8af175218e3b782d320ae237476ee'
PHASE_PLAN = '006c24d11613a1e82b75746c9bddca4623a3ba1d179247a609693093b24fa34c'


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


def accepted_primary_view(group, original, acceptance, contract):
    """Normalize only the two pinned original report schemas without rewriting them."""
    need(original['schema'] == contract['primary_schema'] and
         original['status'] == contract['primary_status'] and
         type(original['modules']) is list and len(original['modules']) == 1,
         'Exact accepted primary schema and original target')
    primary = dict(original)
    row = dict(original['modules'][0])
    if group == 'image':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE' and
             original['plan_sha256'] == acceptance['official_plan_sha256'] and
             original['wrapper_sha256'] == acceptance['wrapper_sha256'],
             'Genuine Image full acceptance with its original top-level plan and wrapper')
    else:
        need(group == 'compact' and original['status'] == row['status'] == 'FULL_KERNEL_PASS' and
             original['full_kernel_acceptance'] is True and original['source_recompile'] is False and
             original['incomplete_official_modules'] == [] and
             acceptance['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Compact full acceptance after its preserved wrapper-only failure')
        need(type(original['complete_recovery_protected_key_count']) is int and
             original['complete_recovery_protected_key_count'] ==
             len(original['complete_recovery_protected_inputs']) == acceptance['recovery_protected_paths'] and
             original['original_official_protected_key_count'] ==
             len(original['protected_inputs']) == acceptance['original_official_protection_entries'],
             'Complete original Compact recovery and official protection maps')
        primary.update(status='PASS',
                       accepted_dependency_modules=original['accepted_import_module_count'],
                       accepted_dependency_compiles=original['old_import_compiles'],
                       accepted_dependency_replays=original['old_proof_replays'],
                       source_recompiles_during_official_gate=0, incomplete_modules=0,
                       protected_file_count=original['original_official_protected_key_count'],
                       plan_sha256=acceptance['original_plan_sha256'],
                       wrapper_sha256=acceptance['recovery_wrapper_sha256'],
                       additional_protected_inputs=original['complete_recovery_protected_inputs'])
        row['endpoints'] = [row['namespace'] + '.' + name for name in row['endpoints']]
        row['invocation_receipt_sha256'] = row['official_invocation_sha256']
    primary['modules'] = [row]
    return primary

def main():
    need(isinstance(SCOPE_REVIEW, str) and len(SCOPE_REVIEW) == 64 and
         all(c in '0123456789abcdef' for c in SCOPE_REVIEW),
         'Actual independent scope/template source review must be bound before any filesystem read')
    need(not (G / 'plan.json').exists() and not (G / 'run_first_replay.py').exists(),
         'Actual plan already prepared; never overwrite')
    need(not (G / 'invocations').exists() and not (G / 'transport_kernel_verification').exists(),
         'Existing official history must be preserved separately')
    for path, pin in [(RC / 'official_gate/run_first_replay.py', OLDWRAPPER),
                      (RC / 'official_gate/independent_replay_review.json', OLD_REVIEW),
                      (RC / 'official_gate/replay_owned_module.py', HELPER),
                      (BRIDGE_ROOT / 'verification.json', BRIDGE), (OLD / 'verification.json', INACTIVE),
                      (NATIVE / 'import_recovery/accepted_imports_restoration.json', RESTORATION),
                      (REACH / 'verification.json', PRIMARY),
                      (NATIVE / 'verification.json', NATIVE_REPORT),
                      (PROFILE / 'import_recovery/accepted_imports_restoration.json', EXTRA_RESTORATION),
                      (D / 'first_compile_operations_review.json', COMPILE_REVIEW),
                      (A / 'verification.json', ANCHOR), (D / 'harness/endpoint_plan.json', SPLAN),
                      (D / 'harness/import_inventory.json', INV), (D / 'harness/compile_new_module.py', HARNESS),
                      (G / 'run_first_replay.py.template', TEMPLATE),
                      (G / 'source_scope.py.inc', SCOPE), (G / 'replay_owned_module.py', HELPER),
                      (G / 'accepted_dependency_contracts.json', '2fdc646e09e73ebc13b5e9c39189ddd2e1cffe246d15ee7184e0eda9803033c3'),
                      (PROFILE / 'verification.json', PROFILE_REPORT),
                      (D / 'compile_preparation/harness/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'source_manifest.json', EVIDENCE_MANIFEST),
                      (INTAKE / 'root_checks.json', ROOT_CHECKS),
                      (INTAKE / 'diagnostic_inventory.json', DIAGNOSTIC_INVENTORY),
                      (INTAKE / 'original_job.log', ORIGINAL_STDOUT),
                      (INTAKE / 'primary.json', COMPILED_REVIEW),
                      (INTAKE / 'independent_actual_strict_review.json', STRICT_PEER),
                      (D / 'original_hosted_compile_source/plan.json', PHASE_PLAN),
                      (G / 'independent_scope_template_review.json', SCOPE_REVIEW),
                      (G / 'history/accepted_family_wrapper.py.template', PARENT_TEMPLATE),
                      (G / 'history/accepted_scope_preparation/source_manifest.json', SCOPE_MANIFEST),
                      (D / 'harness/execution_inputs.json', INPUTS),
                      (D / 'original_hosted_compile_source/source_manifest.json', PHASE_MANIFEST),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'raw/native_runtime_ready.json', ORIGINAL_RUNTIME_READY)]:
        need(sha(path) == pin, 'Pinned preparation input changed: ' + str(path))
    bridge, reachable, anchored = load(BRIDGE_ROOT / 'verification.json'), load(REACH / 'verification.json'), load(A / 'verification.json')
    inactive = load(OLD / 'verification.json')
    recovery = load(NATIVE / 'import_recovery/accepted_imports_restoration.json')
    native = load(NATIVE / 'verification.json')
    profile = load(PROFILE / 'verification.json')
    reverse = load(REVERSE / 'verification.json')
    extra = load(PROFILE / 'import_recovery/accepted_imports_restoration.json')
    rc = load(RC / 'verification.json')
    for report, count, endpoints in [(bridge, 1, 3), (reachable, 3, 7), (anchored, 4, 16), (inactive, 1, 14), (native, 1, 5), (profile, 1, 9), (reverse, 1, 4), (rc, 1, 8)]:
        need(report['status'] == 'PASS' and report['module_count'] == report['fresh_kernel_replays'] == count
             and report['fresh_endpoint_audits'] == endpoints and report['incomplete_modules'] == 0,
             'Actual separate accepted dependency report')
        need(report['compiler_sha256'] == COMPILER and report['checker_sha256'] == CHECKER,
             'Accepted runtime identities')
    inherited = dict(reachable['accepted_module_pins'])
    for row in reachable['modules'] + anchored['modules']:
        identity = {'source': row['source_sha256'], 'object': row['object_sha256']}
        need(row['module'] not in inherited or inherited[row['module']] == identity, 'Conflicting old identity')
        inherited[row['module']] = identity
    need(len(inherited) == 49 and inherited == bridge['accepted_module_pins'], 'Actual Bridge accepted49')
    allowed = dict(inherited)
    for row in bridge['modules']:
        need(row['module'] not in allowed, 'Bridge target is separate')
        allowed[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(len(allowed) == 50 and allowed == inactive['accepted_module_pins'],
         'Exactly fifty imports bound by the accepted InactiveTail report')
    for row in inactive['modules']:
        need(row['module'] not in allowed, 'InactiveTail target is separate')
        allowed[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(len(allowed) == 51, 'Exactly fifty-one accepted prior modules')
    need(recovery['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         recovery['module_count'] == len(set(recovery['modules'])) == 15 and
         recovery['source_compilations'] == recovery['official_replays'] ==
         recovery['accepted_proof_replays'] == recovery['ledger_writes'] == 0 and
         recovery['prior_protected_inputs_before'] == recovery['prior_protected_inputs_after'] and
         recovery['prior_protected_inputs_unchanged'] is True and
         recovery['historical_traces_or_acceptance_keys_reassigned'] is False,
         'Exact original import restoration without proof or acceptance substitution')
    restored = {}
    need(len(recovery['protected_files']) == 30, 'Exactly fifteen restored pairs')
    for entry in recovery['protected_files']:
        need(entry['module'] in recovery['modules'] and entry['kind'] in {'source','object'},
             'Exact restored module and file kind')
        identity = restored.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate restored pair field')
        identity[entry['kind']] = entry['sha256']
    need(set(restored) == set(recovery['modules']), 'Complete restored module set')
    for module, identity in restored.items():
        need(set(identity) == {'source','object'} and module not in allowed,
             'Disjoint complete restored pair')
        allowed[module] = identity
    need(len(allowed) == 66 and allowed == native['accepted_module_pins'],
         'Exactly accepted66 before the NativeWitness target')
    for row in native['modules']:
        need(row['module'] not in allowed, 'NativeWitness target is separate')
        allowed[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(len(allowed) == 67, 'Exactly accepted67 before nine additional imports')
    need(extra['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         extra['module_count'] == len(set(extra['modules'])) == 9 and
         extra['complete_dependency_count'] == 76 and extra['complete_closure_count'] == 77 and
         extra['source_compilations'] == extra['official_replays'] == extra['finite_table_rechecks'] ==
         extra['solver_queries'] == extra['ledger_writes'] == 0 and
         extra['prior_protected_inputs_before'] == extra['prior_protected_inputs_after'] and
         extra['prior_protected_inputs_unchanged'] is True and
         len(extra['prior_protected_inputs_before']) == 182 and
         extra['historical_keys_or_traces_reassigned'] is False,
         'Exact nine accepted imports without changing original182 expectations')
    additional = {}
    need(len(extra['protected_files']) == 18, 'Exactly nine additional accepted pairs')
    for entry in extra['protected_files']:
        need(entry['module'] in extra['modules'] and entry['kind'] in {'source','object'},
             'Additional restored module and kind')
        identity = additional.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate additional input')
        identity[entry['kind']] = entry['sha256']
    need(set(additional) == set(extra['modules']), 'Complete additional set')
    for module, identity in additional.items():
        need(set(identity) == {'source','object'} and module not in allowed,
             'Disjoint additional pair')
        allowed[module] = identity
    need(len(allowed) == 76 and allowed == extra['accepted_dependency_identities'],
         'Exactly76 accepted source/object identities')
    need(allowed == profile['accepted_module_pins'], 'ProfileWitness retains the exact accepted76')
    for record in profile['modules']:
        need(record['module'] not in allowed, 'ProfileWitness target is a separate accepted input')
        allowed[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(allowed) == 77 and allowed == reverse['accepted_module_pins'], 'Exact accepted77 preserved by Reverse')
    for record in reverse['modules']:
        need(record['module'] not in allowed, 'Reverse target is a separate accepted input')
        allowed[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(allowed) == 78 and allowed == rc['accepted_module_pins'],
         'Exactly78 accepted imports retained by RcLeastWitness')
    for record in rc['modules']:
        need(record['module'] not in allowed, 'RcLeastWitness target is a separate accepted input')
        allowed[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(allowed) == 79, 'Exact accepted79 ancestor identities remain unchanged')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    ancestor_pairs = dict(allowed)
    contracts_path = G / 'accepted_dependency_contracts.json'
    need(sha(contracts_path) == '2fdc646e09e73ebc13b5e9c39189ddd2e1cffe246d15ee7184e0eda9803033c3',
         'Exact Image and Compact original acceptance contracts')
    contracts = json.loads(contracts_path.read_bytes())
    need(contracts['status'] == 'BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE' and
         contracts['module'] == MOD and contracts['source_sha256'] == SOURCE and
         contracts['dependency_count'] == 90 and contracts['target_closure'] == 91 and
         set(contracts['groups']) == {'image', 'compact'},
         'Only the two genuinely accepted direct parents')
    closures = {}
    new_dependency_reports = []
    for group in ('image', 'compact'):
        contract = contracts['groups'][group]
        primary_path = D / 'actual_dependency_evidence' / group / 'primary.json'
        review_path = D / 'actual_dependency_evidence' / group / 'independent_review.json'
        need(sha(primary_path) == contract['primary_sha256'] and
             sha(review_path) == contract['independent_review_sha256'],
             'Exact original parent primary and independent full acceptance')
        original = json.loads(primary_path.read_bytes())
        acceptance = json.loads(review_path.read_bytes())
        report = accepted_primary_view(group, original, acceptance, contract)
        new_dependency_reports.append(report)
        need(report['status'] == 'PASS' and
             report['module_count'] == report['fresh_kernel_replays'] == 1 and
             report['fresh_endpoint_audits'] == len(contract['endpoints']) and
             report['incomplete_modules'] == report['accepted_dependency_compiles'] ==
             report['accepted_dependency_replays'] == report['source_recompiles_during_official_gate'] == 0 and
             report['compiler_sha256'] == COMPILER and
             report['checker_sha256'] == CHECKER and
             report['plan_sha256'] == contract['plan_sha256'] and
             report['wrapper_sha256'] == contract['wrapper_sha256'] and
             len(report['accepted_module_pins']) == contract['accepted_dependencies'] ==
             (83 if group == 'image' else 84) and len(report['modules']) == 1,
             'Original separate Image1/4 and Compact1/2 acceptance retains every import')
        parent_pairs = report['accepted_module_pins']
        need(all(parent_pairs.get(name) == pins for name, pins in ancestor_pairs.items()),
             'All seventy-nine historical ancestor identities are preserved')
        record = report['modules'][0]
        dependency_module = contract['module']
        need(record['module'] == dependency_module and dependency_module not in parent_pairs and
             record['endpoints'] == contract['endpoints'] and
             record['source_sha256'] == contract['source_sha256'] and
             record['object_sha256'] == contract['object_sha256'] and
             record['object_bytes'] == contract['object_bytes'] and
             record['compile_receipt_sha256'] == contract['compile_receipt_sha256'],
             'Each accepted direct parent contributes its original source/object pair')
        dependency_rows = [entry for entry in inventory['modules']
                           if entry['module'] == dependency_module]
        need(len(dependency_rows) == 1, 'Exactly one imported direct-parent inventory row')
        dependency_identity = dependency_rows[0]
        need(dependency_identity['source_sha256'] == contract['source_sha256'] and
             dependency_identity['source_bytes'] == contract['source_bytes'] and
             dependency_identity['object_sha256'] == contract['object_sha256'] and
             dependency_identity['object_bytes'] == contract['object_bytes'],
             'Original imported source and object sizes from the pinned inventory')
        if group == 'compact':
            need(record['source_bytes'] == contract['source_bytes'],
                 'Compact original primary also records its source size')
        closure = dict(parent_pairs)
        closure[dependency_module] = {
            'source': record['source_sha256'], 'object': record['object_sha256']}
        closures[group] = closure
    need(len(closures['image']) == 84 and len(closures['compact']) == 85 and
         set(closures['image']).intersection(closures['compact']) == set(ancestor_pairs),
         'Exact Image84 and Compact85 closures with the same79 ancestors')
    inherited = {}
    for closure in closures.values():
        for name, identity in closure.items():
            need(name not in inherited or inherited[name] == identity,
                 'Every shared source/object identity is identical')
            inherited[name] = identity
    need(len(inherited) == 90, 'Exact accepted90 source/object union')
    allowed = inherited
    need(inventory['prospective_total_module_closure'] == 91 and inventory['accepted_dependency_modules'] == 90
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    short_endpoints = ['original_invariant_has_compact_native_witness']
    qualified_endpoints = [NS + '.' + name for name in short_endpoints]
    need(spec['schema'] == 'p196-single-new-compact-native-witness-source-endpoints-v1' and
         spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS and
         spec['source_bytes'] == 4137 and spec['module_count'] == spec['endpoint_count'] == 1 and
         spec['endpoints'] == short_endpoints and spec['qualified_endpoints'] == qualified_endpoints and
         spec['required_import_count'] == spec['accepted_dependency_modules'] == 90 and
         spec['complete_target_closure'] == spec['prospective_total_module_closure'] == 91 and
         spec['direct_imports'] == inventory['direct_imports'] ==
             ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',
              'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'],
         'Exact sole unqualified endpoint, qualified audit and accepted direct imports')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 4137
         and sha(obj) == OBJECT and obj.stat().st_size == OBJECT_BYTES
         and obj.read_bytes()[:5] == b'olean', 'Actual compiled object')
    matches = []
    for path in (D / 'compile_history').glob('*/attempt_*/receipt.json'):
        record = load(path)
        if record.get('module') == MOD and record.get('source_sha256') == SOURCE and record.get('status') == 'COMPILER_SUCCESS':
            matches.append((path, record))
    need(len(matches) == 1, 'Unique genuine successful compile required')
    cp, cr = matches[0]
    log, snapshot = cp.parent / 'compiler.log', cp.parent / 'source.lean.snapshot'
    need(sha(cp) == COMP and cr['returncode'] == 0 and cr['object_sha256'] == OBJECT
         and cr['object_bytes'] == OBJECT_BYTES, 'Actual compile receipt identity')
    need(sha(log) == cr['compiler_log_sha256'] and sha(snapshot) == SOURCE
         and sha(cp.parent / 'module.olean') == OBJECT, 'Retained compile products')
    need(cr['harness_sha256'] == HARNESS and cr['compiler_sha256'] == COMPILER
         and cr['protected_inputs_before'] == cr['protected_inputs_after']
         and cr['protected_inputs_unchanged'] is True, 'Original compile protection')
    need(cr['official_replay'] is False and cr['old_import_build'] is False
         and cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] == 60,
         'Original strict compile scope and limits')
    need(len(inventory['modules']) == 90 and {r['module'] for r in inventory['modules']} == set(allowed),
         'Exact accepted inventory set')
    closure = {}
    graph = {}
    for row in inventory['modules']:
        module = row['module']
        sp = B.joinpath(*module.split('.')).with_suffix('.lean')
        op = sp.with_suffix('.olean')
        need(ROOT / row['source'] == sp and ROOT / row['object'] == op, 'Canonical import paths')
        identity = {'source': sha(sp), 'object': sha(op)}
        need(identity == allowed[module] == {'source': row['source_sha256'], 'object': row['object_sha256']},
             'Source-bound accepted import')
        need(sp.stat().st_size == row['source_bytes'] and op.stat().st_size == row['object_bytes'],
             'Actual import sizes')
        graph[module] = imports(sp)
        need(graph[module] == row['direct_p196_imports'], 'Exact original import edges')
        need(cr['protected_inputs_before'][str(sp)] == identity['source']
             and cr['protected_inputs_before'][str(op)] == identity['object'], 'Compile-time imported bytes')
        closure[module] = identity
    need(cr['protected_inputs_before'][str(source)] == SOURCE, 'Compile-time target source')
    closure[MOD] = {'source': SOURCE, 'object': OBJECT}
    graph[MOD] = imports(source)
    reached, todo = set(), [MOD]
    while todo:
        module = todo.pop()
        if module in reached:
            continue
        need(module in graph, 'Missing transitive source input')
        reached.add(module)
        todo.extend(graph[module])
    need(len(closure) == 91 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_family_wrapper.py.template').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['template_sha256'] == TEMPLATE and
         derivation['forward_exact'] is True and derivation['inverse_exact'] is True and
         derivation['operation_count'] == len(derivation['operations']) == 19 and
         derivation['replacement_count'] == 21,
         'Exact reviewed Family-to-Native cumulative template derivation')
    inverse = template
    for edit in reversed(derivation['operations']):
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['output_sha256'],
             'Exact inverse intermediate template identity')
        positions = edit['positions_in_output']
        need(len(positions) == edit['count'] and positions == sorted(set(positions)),
             'Exact inverse occurrence positions')
        for position in reversed(positions):
            need(inverse[position:position + len(edit['to'])] == edit['to'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['from'] + inverse[position + len(edit['to']):]
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['input_sha256'],
             'Exact inverse parent intermediate identity')
    need(inverse == old, 'Controller must exactly invert to the reviewed Family template')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    root_checks = load(INTAKE / 'root_checks.json')
    original_diagnostics = load(INTAKE / 'diagnostic_inventory.json')
    compiled_review = load(INTAKE / 'primary.json')
    strict_peer = load(INTAKE / 'independent_actual_strict_review.json')
    scope_review = load(G / 'independent_scope_template_review.json')
    need(original_report['schema'] == 'p196-profile-compact-native-witness-hosted-compiled-only-v1' and
         original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == '6eca469555f8c10fcb7a6dd5fc371be0a4d81abf' and
         original_report['run_id'] == 51870105182 and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and original_report['source_sha256'] == SOURCE and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and original_report['accepted_dependencies'] == 90 and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['full_kernel_acceptance'] is False and
         original_report['original_protected_paths'] == 2849 and
         original_report['actual_compile_protection_entries'] == 2850 and
         original_report['planned_official_endpoints'] == qualified_endpoints and
         original_report['original_source_boundary'] == 'SOURCE_ONLY_PREPARATION_HISTORY_PRESERVED',
         'Original repaired compiled-only report without official acceptance')
    need(compiled_review['schema'] == 'p196-native-witness-repair1-original-strict-compilation-root-acceptance-v1' and
         compiled_review['status'] == 'ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING' and
         compiled_review['module'] == MOD and compiled_review['source_commit'] == original_report['source_commit'] and
         compiled_review['run_id'] == 51870105182 and compiled_review['job_id'] == 160364992560 and
         compiled_review['attempt'] == 1 and compiled_review['provider_conclusion'] == 'success' and
         compiled_review['source']['sha256'] == SOURCE and compiled_review['source']['bytes'] == 4137 and
         compiled_review['object']['sha256'] == OBJECT and compiled_review['object']['bytes'] == OBJECT_BYTES and
         compiled_review['compile_receipt']['sha256'] == COMP and
         compiled_review['compiler_log']['sha256'] == sha(log) and
         compiled_review['compiled_only_report']['sha256'] == COMPILED_REPORT and
         compiled_review['compiler_sha256'] == COMPILER and compiled_review['compiler_returncode'] == 0 and
         compiled_review['accepted_dependency_pairs'] == 90 and compiled_review['complete_module_closure'] == 91 and
         compiled_review['original_protected_paths'] == 2849 and compiled_review['compile_protection_entries'] == 2850 and
         compiled_review['exact_before_after_protections'] is True and
         compiled_review['source_object_import_pairs_unchanged'] is True and
         [r['endpoint'] for r in compiled_review['endpoint_compiler_evidence']] == qualified_endpoints and
         compiled_review['strict_root_checks'] == 3076 and compiled_review['actual_new_target_compilations'] == 1 and
         compiled_review['old_import_compiles'] == compiled_review['old_proof_replays'] ==
         compiled_review['official_kernel_replays'] == compiled_review['fresh_imported_endpoint_audits'] == 0 and
         compiled_review['full_kernel_acceptance'] is False and
         compiled_review['required_official_scope'] ==
             {'same_object': True, 'kernel_replays': 1, 'fresh_endpoint_audits': 1, 'source_recompile': False},
         'Actual Root strict-only acceptance and sole remaining same-object replay/audit')
    need(strict_peer['schema'] == 'p196-profile-compact-native-witness-original-repair1-strict-independent-review-v1' and
         strict_peer['status'] == 'PASS_PROFILE_COMPACT_NATIVE_WITNESS_ORIGINAL_STRICT_COMPILATION_REVIEW' and
         strict_peer['reviewed_commit'] == 'd92d321f69bf424bc7eed4c441050b7c211f4e83' and
         strict_peer['primary_sha256'] == COMPILED_REVIEW and
         strict_peer['source_commit'] == compiled_review['source_commit'] and
         strict_peer['original_run_id'] == compiled_review['run_id'] and
         strict_peer['original_job_id'] == compiled_review['job_id'] and strict_peer['original_attempt'] == 1 and
         strict_peer['source'] == compiled_review['source'] and strict_peer['object'] == compiled_review['object'] and
         strict_peer['compile_receipt'] == compiled_review['compile_receipt'] and
         strict_peer['compiler_log'] == compiled_review['compiler_log'] and
         strict_peer['compiled_only_report'] == compiled_review['compiled_only_report'] and
         strict_peer['accepted_dependency_modules'] == strict_peer['accepted_import_module_count'] == 90 and
         strict_peer['complete_target_closure'] == 91 and strict_peer['original_protected_paths'] == 2849 and
         strict_peer['compile_protection_entries'] == 2850 and strict_peer['exact_before_after_protections'] is True and
         strict_peer['all_accepted_source_object_pairs_unchanged'] is True and
         strict_peer['strict_compile_accepted'] is True and strict_peer['official_acceptance'] is False and
         strict_peer['full_kernel_acceptance'] is False and
         strict_peer['required_official_replays'] == strict_peer['required_fresh_endpoint_audits'] == 1 and
         strict_peer['target_compiler_calls'] == strict_peer['checker_calls'] == strict_peer['old_proof_replays'] == 0 and
         strict_peer['original_intake_closed'] is True and strict_peer['original_artifact_remains_unread'] is True,
         'Independent raw-object strict acceptance without an extra compiler or official call')
    previous = compiled_review['previous_failed_compile']
    need(previous == {
             'source': 'c86ac5e2ae59c251577b719d028f08e7eb75089a',
             'run': 51866189308, 'custody': '58125cb6174eff7989c158a07fda84ec364e9b08',
             'source_sha256': '15cca6f24d7ae5316a67ff2dc48471ba70b381642c5c321cd61069e0d1611428',
             'same_source_retried': False} and strict_peer['previous_failed_compile'] == previous,
         'Original different-source failure remains separate from the repaired-source compilation')
    phase_plan = load(D / 'original_hosted_compile_source/plan.json')
    failed = phase_plan['original_failed_compile']
    failed_rows = phase_plan['preserved_failed_compile_files']
    need(failed['source_commit'] == previous['source'] and failed['run_id'] == previous['run'] and
         failed['job_id'] == 160352373152 and failed['status'] == 'COMPILER_ERROR' and
         failed['old_source_sha256'] == previous['source_sha256'] and failed['original_protected_paths'] == 2808 and
         failed['receipt_sha256'] == '76798c862cf93f6bb300a7df15c8f8351c780a84f9e074449ff701ef2cf5e27f' and
         len(failed_rows) == 23 and len({r['role'] for r in failed_rows}) == 23,
         'Exact reviewed original failure and twenty-three retained roles')
    failure_paths = {}
    for entry in failed_rows:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and
             relative.as_posix() == entry['path'] and relative.parts[0] == 'prior_failed_compile',
             'Canonical original failure path')
        path = D / relative
        destination = Path(entry['workspace_path'])
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == entry['bytes'] and
             sha(path) == entry['sha256'] and destination.is_file() and not destination.is_symlink() and
             destination.stat().st_size == entry['bytes'] and sha(destination) == entry['sha256'],
             'Original failure bytes and original workspace aliases preserved')
        failure_paths[entry['role']] = path
    failed_manifest = load(failure_paths['custody_manifest'])
    need(failed_manifest['schema'] == 'p196-profile-compact-native-witness-original-first-compile-custody-v1' and
         failed_manifest['status'] == 'ORIGINAL_RAW_CUSTODY_ONLY_NOT_PROOF_ACCEPTANCE' and
         failed_manifest['source_commit'] == previous['source'] and failed_manifest['run_id'] == previous['run'] and
         failed_manifest['job_id'] == 160352373152 and failed_manifest['run_attempt'] == 1 and
         failed_manifest['original_intake_closed'] is True and
         len(failed_manifest['exact_original_bodies']) == 19 and
         {r['role'] for r in failed_manifest['exact_original_bodies']} |
             {'custody_manifest', 'original_execution_inputs', 'source_derivation', 'canonical_original_runtime_READY'} ==
             set(failure_paths),
         'All nineteen original failure bodies remain original history')
    by_failed_role = {r['role']: r for r in failed_rows}
    for entry in failed_manifest['exact_original_bodies']:
        need(by_failed_role[entry['role']]['sha256'] == entry['sha256'] and
             by_failed_role[entry['role']]['bytes'] == entry['bytes'] and
             by_failed_role[entry['role']]['git_blob'] == entry['git_blob'],
             'Original failure custody agrees with each preserved exact blob')
    failed_receipt = load(failure_paths['compiler_stage_receipt'])
    failed_inputs = load(failure_paths['original_execution_inputs'])
    failed_map = {r['path']: r['sha256'] for r in failed_inputs['protected_files']}
    need(len(failed_map) == len(failed_inputs['protected_files']) == 2807 and str(source) not in failed_map,
         'Original failed first-source input map retains all2807 prior files')
    failed_map[str(source)] = previous['source_sha256']
    need(failed_receipt['status'] == 'COMPILER_ERROR' and failed_receipt['returncode'] == 1 and
         failed_receipt['module'] == MOD and failed_receipt['source_sha256'] == previous['source_sha256'] and
         failed_receipt['compiler_sha256'] == COMPILER and failed_receipt['timeout_seconds'] == 60 and
         failed_receipt['virtual_memory_limit_bytes'] == 8 * 1024**3 and
         failed_receipt['official_replay'] is False and failed_receipt['old_import_build'] is False and
         failed_receipt['protected_inputs_unchanged'] is True and
         failed_receipt['protected_inputs_before'] == failed_receipt['protected_inputs_after'] == failed_map and
         failed_receipt['compiler_log_sha256'] == sha(failure_paths['compiler_stage_log']) and
         'object_sha256' not in failed_receipt and 'object_bytes' not in failed_receipt,
         'Original2808 map and failed compiler outcome preserved without an object')
    repair = load(failure_paths['source_derivation'])
    old_snapshot = failure_paths['compiler_stage_source_snapshot'].read_text()
    old_binder, new_binder = '(∀ w : Word,', '(∀ w : Agent107.FoldedTransducer.Word,'
    need(sha(failure_paths['compiler_stage_source_snapshot']) == previous['source_sha256'] and
         old_snapshot.count(old_binder) == 1 and old_snapshot.replace(old_binder, new_binder) == source.read_text() and
         repair['parent_source_sha256'] == previous['source_sha256'] and repair['source_sha256'] == SOURCE and
         repair['source_bytes'] == 4137 and repair['forward_exact'] is True and repair['inverse_exact'] is True and
         repair['proof_statement_and_body_otherwise_byte_identical'] is True,
         'Sole concrete Word annotation repair and unchanged mathematical body')
    need(root_checks['schema'] == 'p196-native-witness-repair1-strict-original-metadata-validation-v1' and
         root_checks['status'] == 'PASS_REPAIRED_NATIVE_WITNESS_STRICT_ORIGINAL_RECEIPTS_OFFICIAL_PENDING' and
         type(root_checks['checks']) is list and len(root_checks['checks']) == 3076 and
         all(type(row) is dict and row.get('pass') is True for row in root_checks['checks']) and
         root_checks['metadata_only'] is True and root_checks['subject_calls'] == 0,
         'All3076 actual Root strict checks retained in their genuine object schema')
    need(compiled_review['original_log']['sha256'] == ORIGINAL_STDOUT and
         compiled_review['original_log']['bytes'] == (INTAKE / 'original_job.log').stat().st_size and
         compiled_review['original_decoder_binding_commit'] == '74a9acdd1ee258454781d8af78d0875e91bcb07b' and
         compiled_review['original_decoder_binding_sha256'] ==
             '8b09e39758cc6d386cf3fa718baf3f30076ddf4dd2645e072075bc6a55e47ecb' and
         compiled_review['original_log_acquisitions'] == compiled_review['original_decoder_invocations'] == 1 and
         compiled_review['decoded_frames'] == 2019 and compiled_review['decoded_original_bodies'] == 20 and
         compiled_review['artifact_downloads'] == compiled_review['archive_reads'] == 0,
         'Closed original stdout custody without an additional original intake')
    need(original_diagnostics['schema'] == 'p196-native-witness-repair1-strict-evidence-index-v1' and
         original_diagnostics['raw_custody_commit'] == '300f17d194f4f1c8da16ea18f2588612ad79866d' and
         original_diagnostics['raw_custody_manifest_sha256'] == EVIDENCE_MANIFEST and
         original_diagnostics['source_packet_commit'] == COMMIT and
         original_diagnostics['source_API_review_commit'] == 'a958266abe32aa48d304ebd17b5b68952db47858' and
         original_diagnostics['operations_peer_commit'] == 'fb89733045d7f49ac876c4668fc7bcc9972ec66c' and
         len(original_diagnostics['original_bodies']) == 20 and original_diagnostics['raw_bytes_reserialized'] is False,
         'Exact original twenty-body evidence index')
    need(scope_review['status'] == 'PASS_PROFILE_COMPACT_NATIVE_WITNESS_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE' and
         scope_review['reviewed_commit'] == 'c6167a5451b949cd2ef7a8ac49b103d4a954aa4d' and
         scope_review['scope_sha256'] == SCOPE and scope_review['template_sha256'] == TEMPLATE and
         scope_review['helper_sha256'] == HELPER and scope_review['source_sha256'] == SOURCE and
         scope_review['source_bytes'] == 4137 and scope_review['module_count'] == scope_review['endpoint_count'] == 1 and
         scope_review['accepted_imports'] == 90 and scope_review['target_closure'] == 91 and
         scope_review['protected_compile_inputs'] == 2849 and scope_review['distinct_compile_payloads'] == 1600 and
         scope_review['source_manifest_sha256'] == SCOPE_MANIFEST and
         scope_review['actual_plan_bound'] is False and scope_review['proof_calls'] == 0,
         'Genuine independent repaired scope/template review')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 2849, 'All original2849 expectations')
    original_ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    fresh_runtime = D / 'hosted_official_runtime'
    need(str(original_ready) not in original_map and fresh_runtime != original_ready.parent and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'Fresh official runtime is disjoint from every original2849 input and the original READY')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 2850,
         'The exact complete original compile-time map, without projection')
    files = {}

    def keep(path, expected=None):
        need(path.is_file() and not path.is_symlink(), 'Missing regular protected file: ' + str(path))
        value = sha(path)
        if expected is not None:
            need(value == expected, 'Protected old bytes changed: ' + str(path))
        key = str(path.relative_to(ROOT))
        pin = {'sha256': value, 'bytes': path.stat().st_size}
        need(key not in files or files[key] == pin, 'Conflicting protected path')
        files[key] = pin

    for path, value in cr['protected_inputs_before'].items():
        keep(Path(path), value)
    for path, value in reverse['protected_inputs'].items():
        keep(ROOT / path, value)
    for path, value in rc['protected_inputs'].items():
        keep(ROOT / path, value)
    for dependency_report in new_dependency_reports:
        for path, value in dependency_report['protected_inputs'].items():
            keep(ROOT / path, value)
        for path, value in dependency_report.get('additional_protected_inputs', {}).items():
            keep(ROOT / path, value)
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    preserved = load(INTAKE / 'source_manifest.json')
    need(preserved['schema'] == 'p196-native-witness-repair1-compile-original-raw-custody-v1' and
         preserved['status'] == 'EXACT_RAW_BYTES_RETAINED_NO_PROOF_ACCEPTANCE' and
         preserved['original_source_commit'] == compiled_review['source_commit'] and
         preserved['original_run_id'] == 51870105182 and preserved['original_job_id'] == 160364992560 and
         preserved['original_attempt'] == 1 and preserved['intake_closed'] is True and
         preserved['original_log_acquisitions'] == preserved['original_decoder_invocations'] == 1 and
         preserved['original_log_sha256'] == ORIGINAL_STDOUT and preserved['original_log_bytes'] == 8313348 and
         preserved['frames'] == 2019 and preserved['raw_bytes'] == 6027509 and
         preserved['raw_receipts_reserialized'] is False and preserved['proof_acceptance'] is False and
         preserved['original_artifact']['id'] == 17880599003 and preserved['original_artifact']['unread'] is True and
         preserved['raw_bodies'] == original_diagnostics['original_bodies'] and len(preserved['raw_bodies']) == 20,
         'Genuine closed twenty-body stdout custody; unread original archive remains separate')
    seen, selected = set(), {}
    custody_prefix = 'reproduction/actual196_profile_compact_native_witness_41ada/original_repair1_compile_result_51870105182/raw/'
    for entry in preserved['raw_bodies']:
        full = entry['repository_path']
        need(type(full) is str and full.startswith(custody_prefix), 'Exact original custody prefix')
        relative = Path(full[len(custody_prefix):])
        need(not relative.is_absolute() and '..' not in relative.parts and
             relative.as_posix() == full[len(custody_prefix):] and len(relative.parts) == 1 and
             full not in seen and entry['role'] not in selected, 'Canonical unique original raw role')
        seen.add(full)
        member = INTAKE / 'raw' / relative
        need(member.stat().st_size == entry['bytes'], 'Original preserved size')
        keep(member, entry['sha256'])
        selected[entry['role']] = entry
    records = preserved['diagnostic_records']
    need(len(selected) == 20 and len(records) == 23 and
         len({r['role'] for r in records}) == 23, 'All twenty bodies and twenty-three original roles')
    present, absent = set(), set()
    for record in records:
        if record['status'] == 'EXACT_RAW_BYTES':
            need(record['role'] in selected and record['role'] not in present and
                 selected[record['role']]['sha256'] == record['sha256'] and
                 selected[record['role']]['bytes'] == record['bytes'] and
                 selected[record['role']]['original_path'] == record['path'],
                 'Original raw diagnostic identity and actual path')
            present.add(record['role'])
        else:
            need(record['status'] == 'ABSENT_FROM_THIS_EXECUTION', 'No inferred diagnostic status')
            absent.add(record['role'])
    need(present == set(selected) and absent == {'coordinator_failure', 'restoration_failure', 'native_runtime_failed'},
         'Original actual success observations and exact absences')
    need(selected['compiler_stage_receipt']['sha256'] == selected['compiler_workspace_receipt']['sha256'] == COMP and
         selected['compiler_stage_log']['sha256'] == selected['compiler_workspace_log']['sha256'] == sha(log) and
         selected['compiler_stage_source_snapshot']['sha256'] == SOURCE and
         selected['compiler_stage_object']['sha256'] == OBJECT and
         selected['compiler_stage_object']['bytes'] == OBJECT_BYTES,
         'Raw original receipt/log/snapshot/object retained byte-exactly')
    keep(INTAKE / 'source_manifest.json', EVIDENCE_MANIFEST)
    keep(INTAKE / 'primary.json', COMPILED_REVIEW)
    keep(INTAKE / 'independent_actual_strict_review.json', STRICT_PEER)
    keep(original_ready, ORIGINAL_RUNTIME_READY)
    need(original_ready.stat().st_size == 4063 and
         sha(INTAKE / 'raw/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original repaired first-compile READY retained at its canonical path')
    for manifest_root, manifest_name, manifest_sha, count in [
            (G / 'history/accepted_scope_preparation', 'source_manifest.json', SCOPE_MANIFEST, 175),
            (D / 'original_hosted_compile_source', 'source_manifest.json', PHASE_MANIFEST, 394)]:
        original_manifest = load(manifest_root / manifest_name)
        need(len(original_manifest['files']) == count, 'Complete original source-preparation inventory')
        if manifest_root == D / 'original_hosted_compile_source':
            need(original_manifest['schema'] == 'p196-hosted-profile-compact-native-witness-source-manifest-v1' and
                 original_manifest['status'] == 'REPAIRED_SOURCE_ONLY_PENDING_INDEPENDENT_OPERATIONS_REVIEW' and
                 original_manifest['module'] == MOD and original_manifest['module_count'] == 1 and
                 original_manifest['endpoint_count'] == 1 and original_manifest['source_sha256'] == SOURCE and
                 original_manifest['source_bytes'] == 4137 and
                 original_manifest['accepted_dependencies'] == 90 and original_manifest['target_closure'] == 91 and
                 original_manifest['protected_paths'] == 2849 and original_manifest['distinct_payloads'] == 1600 and
                 original_manifest['prospective_compile_protection_entries'] == 2850 and
                 original_manifest['source_API_review_sha256'] == SOURCE_REVIEW and
                 original_manifest['original_compiler_failure_preserved'] is True and
                 original_manifest['original_failed_bodies_preserved'] == 19,
                 'Exact repaired-source phase manifest and unchanged compile protection boundary')
        else:
            need(original_manifest['schema'] == 'p196-compact-native-witness-repaired-first-official-scope-manifest-v1' and
                 original_manifest['module'] == MOD and original_manifest['module_count'] == 1 and
                 original_manifest['endpoint_count'] == 1 and original_manifest['source_sha256'] == SOURCE and
                 original_manifest['source_bytes'] == 4137 and original_manifest['scope_sha256'] == SCOPE and
                 original_manifest['template_sha256'] == TEMPLATE and original_manifest['helper_sha256'] == HELPER and
                 original_manifest['accepted_imports'] == 90 and original_manifest['target_closure'] == 91 and
                 original_manifest['protected_compile_inputs'] == 2849 and original_manifest['distinct_compile_payloads'] == 1600 and
                 original_manifest['actual_plan_bound'] is False and original_manifest['proof_calls'] == 0,
                 'Exact reviewed repaired official scope remains source-only historical preparation')
        seen_source = set()
        for entry in original_manifest['files']:
            relative = Path(entry['path'])
            need(not relative.is_absolute() and '..' not in relative.parts and
                 relative.as_posix() == entry['path'] and entry['path'] not in seen_source,
                 'Canonical unique original source-preparation path')
            seen_source.add(entry['path'])
            member = manifest_root / relative
            need(member.stat().st_size == entry['bytes'], 'Original source-preparation size')
            keep(member, entry['sha256'])
        keep(manifest_root / manifest_name, manifest_sha)
    for module in closure:
        sp = B.joinpath(*module.split('.')).with_suffix('.lean')
        keep(sp)
        keep(sp.with_suffix('.olean'))
    for path in [REVERSE / 'verification.json', PROFILE / 'verification.json', NATIVE / 'verification.json', NATIVE / 'import_recovery/accepted_imports_restoration.json',
                 PROFILE / 'import_recovery/independent_source_review.json', D / 'source_api_review.json',
                 OLD / 'verification.json', BRIDGE_ROOT / 'verification.json', REACH / 'verification.json', A / 'verification.json',
                 PROFILE / 'import_recovery/accepted_imports_restoration.json', D / 'first_compile_installation.json',
                 D / 'harness/execution_inputs.json', D / 'harness/endpoint_plan.json', D / 'first_compile_operations_review.json',
                 REVERSE / 'official_gate/independent_replay_review.json',
                 D / 'harness/import_inventory.json', D / 'harness/compile_new_module.py', D / 'original_hosted_compile_source/source_manifest.json',
                 G / 'source_scope.py.inc', G / 'run_first_replay.py.template', G / 'replay_owned_module.py',
                 G / 'accepted_dependency_contracts.json',
                 G / 'wrapper_derivation.json', G / 'history/accepted_family_wrapper.py.template', Path(__file__),
                 RC / 'verification.json', RC / 'official_gate/independent_replay_review.json',
                 RC / 'official_gate/run_first_replay.py', D / 'compile_preparation/harness/endpoint_plan.json',
                 D / 'hosted_first_compile/compiled_only_report.json',
                 G / 'freezer_derivation.json', G / 'scope_derivation.json',
                 G / 'source_preparation.json', G / 'manifest.json', G / 'actual_inputs.json',
                 G / 'independent_scope_template_review.json',
                 cp, log, snapshot, cp.parent / 'module.olean']:
        keep(path)
    for directory in [D / 'compile_preparation_history', D / 'compile_history',
                      D / 'source_packet', D / 'harness/history', D / 'prepared_source',
                      D / 'hosted_first_compile', D / 'original_hosted_compile_source',
                      D / 'original_compile_evidence', D / 'actual_dependency_evidence', G / 'history']:
        for path in sorted(directory.rglob('*')):
            if path.is_file():
                keep(path)
    files = dict(sorted(files.items()))
    allowed = dict(sorted(allowed.items()))
    closure = dict(sorted(closure.items()))
    row = {'name': 'ProfileCompactNativeWitness', 'module': MOD, 'namespace': NS,
           'endpoints': list(short_endpoints),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-compact-native-witness-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 1,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileCompactNativeWitness': closure},
            'accepted_import_module_count': 90, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
            'source_recompile': False, 'compiler_sha256': COMPILER, 'checker_sha256': CHECKER,
            'per_step_seconds': 1200, 'address_space_limit_bytes': 8 * 1024**3,
            'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
            'prior_reachable_verification_sha256': PRIMARY, 'prior_anchored_verification_sha256': ANCHOR,
            'prior_bridge_verification_sha256': BRIDGE, 'prior_inactive_tail_verification_sha256': INACTIVE,
            'prior_native_imports_restoration_sha256': RESTORATION,
            'prior_native_witness_verification_sha256': NATIVE_REPORT,
            'restored_imports_receipt_sha256': EXTRA_RESTORATION, 'concrete_profile_witness_transport_scope': True,
            'prior_profile_witness_verification_sha256': PROFILE_REPORT,
            'new_reverse_collector_clause_correspondence': False,
            'prior_reverse_verification_sha256': REVERSE_REPORT,
            'compiled_only_result_commit': 'd92d321f69bf424bc7eed4c441050b7c211f4e83',
            'compiled_only_acceptance_commit': 'd92d321f69bf424bc7eed4c441050b7c211f4e83',
            'compiled_only_source_commit': '6eca469555f8c10fcb7a6dd5fc371be0a4d81abf',
            'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51870105182,
            'original_compile_job': 160364992560, 'original_compile_artifact': 17880599003,
            'original_compile_archive_sha256': '80f24228137d97a29cdcfed9aa527f91f4c4531aa5973201a445309c11e41ff3',
            'original_compile_archive_downloaded': False, 'original_evidence_custody': 'SELECTED_ORIGINAL_STDOUT_BYTES',
            'original_root_checks_sha256': ROOT_CHECKS,
            'original_compile_evidence_manifest_sha256': EVIDENCE_MANIFEST,
            'original_stdout_sha256': ORIGINAL_STDOUT, 'original_diagnostic_inventory_sha256': DIAGNOSTIC_INVENTORY,
            'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'independent_actual_strict_peer_sha256': STRICT_PEER,
            'independent_actual_strict_peer_commit': '0358486011f6213aa348ea6cd7433443faa85c64',
            'scope_template_review_sha256': SCOPE_REVIEW,
            'global_target_compile_ordinal': 2, 'original_compile_attempt': 1,
            'previous_failed_compile': previous, 'same_failed_source_retried': False,
            'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
            'original_runtime_ready_path': str(original_ready.relative_to(ROOT)),
            'fresh_official_runtime_destination': str(fresh_runtime),
            'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_compact_native_witness': True, 'chosen_witness_only': True,
            'original_invariant_premise_required': True, 'actual_Reach_cut_support_constructed': True,
            'symbolic_compact_clauses_only': True, 'invariant_existence_asserted': False,
            'both_native_transition_columns_preserved': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-compact-native-witness-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 1, 'accepted_imports': 90, 'closure_modules': 91,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
