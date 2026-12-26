#!/usr/bin/env python3
"""Freeze actual ProfileTransitionImage compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_transition_image/first_compile'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage'
SOURCE = '8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5'
OBJECT = '7ae5d02861d1f4a7fc502f285d9ad1cf3c573a70fdb6496bacbd8dfbd75da9f2'
OBJECT_BYTES = 114272
COMP = '3cae9f23bfe87f57f81d6287a1959c53330a07b5683a1d6e1080381fe00542bb'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = '478a28d5e7aa4726a659e2860cd984018b113fbfaaf1c4cf21c3c0b004079dee'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '89aaa0162e228a0a9b5f61af35b269afa80e12c25f6b8013c30f64913c2f91bd'
INV = '7789dc9c82aa7808d897dbc8a75fe8cd01a5205f3710b957cfef07f694714275'
HARNESS = '0a792c48b8d2a99c5da380366b2804749d44b984ad5497544ee4ceef1a5c8614'
TEMPLATE = 'c7c9c84af23db063a939344bf781e9e47a2928c55adfdead7d9d69c1f1a09739'
SCOPE = 'f6a58adc0608eb7718213d1e64722bdd82ede02b49ecd479f9316a5c8d1d0ad2'
COMMIT = 'fc3b2591de8f52683fbe79e992d3fe903ef5ab0e'
SUBDIR = 'reproduction/actual196_profile_transition_image_41ada/first_compile_preparation'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '89aaa0162e228a0a9b5f61af35b269afa80e12c25f6b8013c30f64913c2f91bd'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = 'b1e114ce061932f0d779f73418e07df22308b9f3a7c5e551689fd89c55a38d9e'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = 'f86777ec2b72982b75a2bb0ee840a64ecbe00e54add83a2fa07d9d59a47af221'
EVIDENCE_MANIFEST = '56db746621e67f4e40b7fee5281a9507bc37168984b762efadbf652145fc726a'
COMPILED_READBACK = 'b7a0b2445ce078812e3e5dccca6b7bf42c93301c9c489f6daf933e894c159116'
DECODE_RECEIPT = 'fe1c8ccb5f058b9ee83d7401d192a5c929fd12b83d12fa5d502808531d00255c'
ORIGINAL_STDOUT = '62c1670090133e2935b8931f59dc8569f36366639bcd2f9cd0944901d56f9cc9'
COMPILED_REVIEW = 'f15a83daf3f5459b5d9c5c863309d88effae9c5ad8c429a4058f2aaf258d3afa'
SCOPE_REVIEW = 'd3ab32b30e2a14830606c26ade6b33b8ac768d7f033ba3b3f111136483911590'
PARENT_TEMPLATE = '62e7ab9227af1f44df930c157ad8081f1d2c498bc7f9fe76e9c0217041ef79a4'
ORIGINAL_RUNTIME_READY = 'd797eee0f93d2876068777c0bf9b17033a6596e07553de0e76eb75b5a730b3ca'
JOINT_REPORT = '8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5'
SCOPE_MANIFEST = '0b7968ceee8f5c51eb511734b7e19b46367b6a4f39871d8bd6c5a1dbdf338818'
INPUTS = '36336ab30a6683770c7e1f3b25c090e9ff577c7a7c9ab80c037842f976853109'
PHASE_MANIFEST = 'd51620a21ef3abb2fde516ae560b32f7288981286e963c763be0503345ac2386'
ORIGINAL_SOURCE_COMMIT = '9b4856c3d609f04065a68930f0e2631be6cc6a5e'
ORIGINAL_RUN = 51821480640
ORIGINAL_JOB = 160209212277
ORIGINAL_ARTIFACT = 17861474726
ORIGINAL_ARCHIVE_SHA256 = 'be6c446590a103dd038a3ba45694e94c003869bf5ed27b791e727206344cb140'
COMPILED_RESULT_COMMIT = 'f44d422430f7872cca87710d3b05c1f4420fbe87'
COMPILED_ACCEPTANCE_COMMIT = '46d7d7a46240d828a70b256d90b5426c5d43efd4'
ORIGINAL_READBACK_CHECK_COUNT = 9607
ROOT_COMPILED_REVIEW_CHECK_COUNT = 29
ORIGINAL_DECODE_FRAME_COUNT = 1188
ORIGINAL_CUSTODY_ENTRY_COUNT = 63
ORIGINAL_READY_BYTES = 3943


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
    need(all(value is not None for value in [OBJECT, OBJECT_BYTES, COMP, COMPILE_REVIEW, COMPILED_REPORT, EVIDENCE_MANIFEST, COMPILED_READBACK, DECODE_RECEIPT, ORIGINAL_STDOUT, COMPILED_REVIEW, ORIGINAL_RUNTIME_READY, ORIGINAL_ARTIFACT, ORIGINAL_ARCHIVE_SHA256, COMPILED_RESULT_COMMIT, COMPILED_ACCEPTANCE_COMMIT, ORIGINAL_READBACK_CHECK_COUNT, ROOT_COMPILED_REVIEW_CHECK_COUNT, ORIGINAL_DECODE_FRAME_COUNT, ORIGINAL_CUSTODY_ENTRY_COUNT, ORIGINAL_READY_BYTES]),
         'Actual original compile evidence and independent acceptance are still unbound')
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
                      (PROFILE / 'verification.json', PROFILE_REPORT),
                      (D / 'prepared_source/harness/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'actual_dependency_evidence/joint/primary.json', JOINT_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'compiled_result_manifest.json', EVIDENCE_MANIFEST),
                      (INTAKE / 'preservation/metadata_validation_summary.json', COMPILED_READBACK),
                      (INTAKE / 'metadata/original_decode_invocation.json', DECODE_RECEIPT),
                      (INTAKE / 'provider/original_job.log', ORIGINAL_STDOUT),
                      (INTAKE / 'root_compiled_only_review.json', COMPILED_REVIEW),
                      (G / 'independent_scope_template_review.json', SCOPE_REVIEW),
                      (G / 'history/accepted_joint_wrapper.py.template', PARENT_TEMPLATE),
                      (G / 'history/accepted_scope_preparation/manifest.json', SCOPE_MANIFEST),
                      (D / 'harness/execution_inputs.json', INPUTS),
                      (D / 'prepared_source/source_manifest.json', PHASE_MANIFEST),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'original_stdout/native_runtime_ready.json', ORIGINAL_RUNTIME_READY)]:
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
    base_dependencies = dict(allowed)
    for key, module_name, primary_sha, expected_source, expected_object, audit_count, parent_count in (
        ('z', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport',
         'c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9',
         '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9',
         'fe3bddeb0188fadc0096c4681013696531f9a0e6ac7c59ba404a438db45c731b', 8, 79),
        ('route', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection',
         'd191955b87078de8d2d337fb11535477dad7863a43e329ed26dfd5f6aaee61ba',
         'ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b',
         '3fbed90b141cac5de39cde96c1b16c0335405eaef5c2ef63b4143e71ee234ff8', 4, 79),
        ('cutoff', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound',
         'e83d49aa4d81b2098158679ea6f1fccd9c2f45935f285f3f0be546a409dadb55',
         'b8d088a4432b2a9546e399faad7b4dd3e0fbd21c68ed6f2989ca0f9c2ba5be54',
         '128c0f02bc9e0874234a42ed7bd76306c76d1a5d0a5245d9b6014ed7d6ef03e8', 8, 78)):
        report_path = ROOT / 'profile_strengthened_witness/first_compile/actual_dependency_evidence' / key / 'primary.json'
        need(sha(report_path) == primary_sha, 'Exact separately accepted dependency primary')
        report = json.loads(report_path.read_bytes())
        need(report['status'] == 'PASS' and type(report['incomplete_modules']) is int and
             report['incomplete_modules'] == 0 and
             type(report['module_count']) is int and report['module_count'] == 1 and
             type(report['fresh_kernel_replays']) is int and report['fresh_kernel_replays'] == 1 and
             type(report['fresh_endpoint_audits']) is int and report['fresh_endpoint_audits'] == audit_count and
             report['accepted_dependency_modules'] == parent_count and
             report['logical_module_count'] == parent_count + 1 and
             report['accepted_dependency_compiles'] == report['accepted_dependency_replays'] ==
             report['source_recompiles_during_official_gate'] == 0 and
             report['compiler_sha256'] == COMPILER and
             report['checker_sha256'] == CHECKER and
             report['helper_sha256'] == HELPER, 'Complete separately accepted first proof')
        parent_pins = base_dependencies if key != 'cutoff' else rc['accepted_module_pins']
        need(len(parent_pins) == parent_count and report['accepted_module_pins'] == parent_pins,
             'Every original accepted parent pair is unchanged')
        need(len(report['modules']) == 1 and module_name not in allowed,
             'One distinct accepted dependency')
        record = report['modules'][0]
        need(record['module'] == module_name and record['source_sha256'] == expected_source and
             record['object_sha256'] == expected_object and
             ((key == 'cutoff' and record['first_successful_official_replay'] is True and
               type(record['prior_interrupted_official_attempts']) is int and
               record['prior_interrupted_official_attempts'] == 1) or
              (key != 'cutoff' and record['first_official_replay'] is True)) and
             len(record['endpoints']) == audit_count and
             record['closure_modules'] == parent_count + 1 and
             record['source_recompiles_during_official_gate'] == record['old_import_replays'] == 0,
             'Exact accepted dependency source, object and endpoint scope')
        if key == 'cutoff':
            need(report['original_interrupted_attempt_classification'] == 'UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED' and
                 report['original_interrupted_receipt_relabelled'] is False and
                 len(report['original_interruption_inputs']) == 16,
                 'Original interrupted Cutoff attempt remains unknown')
        allowed[module_name] = {'source': expected_source, 'object': expected_object}
    strengthened_path = D / 'actual_dependency_evidence/joint/primary.json'
    strengthened_review_path = D / 'actual_dependency_evidence/joint/independent_review.json'
    need(sha(strengthened_path) == '8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5' and
         sha(strengthened_review_path) == 'a54264f9840c9782c7a3d26496a91979da1ae60b5645c36a92c2dd726830e69f',
         'Exact accepted Joint primary and original independent acceptance')
    strengthened = json.loads(strengthened_path.read_bytes())
    strengthened_review = json.loads(strengthened_review_path.read_bytes())
    need(strengthened['status'] == 'PASS' and type(strengthened['incomplete_modules']) is int and
         strengthened['incomplete_modules'] == 0 and
         type(strengthened['module_count']) is int and strengthened['module_count'] == 1 and
         type(strengthened['fresh_kernel_replays']) is int and strengthened['fresh_kernel_replays'] == 1 and
         type(strengthened['fresh_endpoint_audits']) is int and strengthened['fresh_endpoint_audits'] == 1 and
         strengthened['accepted_dependency_modules'] == 82 and strengthened['logical_module_count'] == 83 and
         strengthened['accepted_dependency_compiles'] == strengthened['accepted_dependency_replays'] ==
         strengthened['source_recompiles_during_official_gate'] == 0 and
         strengthened['compiler_sha256'] == COMPILER and
         strengthened['checker_sha256'] == CHECKER and
         strengthened['helper_sha256'] == HELPER,
         'Complete original accepted Joint one-module one-endpoint proof')
    need(len(allowed) == 82 and allowed == strengthened['accepted_module_pins'] and
         len(strengthened['modules']) == 1, 'Every original accepted Joint parent pair remains exact')
    strengthened_record = strengthened['modules'][0]
    need(strengthened_record['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness' and
         strengthened_record['source_sha256'] == '470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca' and
         strengthened_record['object_sha256'] == 'de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e' and
         type(strengthened_record['object_bytes']) is int and strengthened_record['object_bytes'] == 203512 and
         strengthened_record['first_official_replay'] is True and strengthened_record['closure_modules'] == 83 and
         strengthened_record['endpoints'] == ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.concrete_strengthened_witness'] and
         strengthened_record['source_recompiles_during_official_gate'] == strengthened_record['old_import_replays'] == 0 and
         strengthened_record['module'] not in allowed, 'Actual accepted Joint source/object and first proof')
    need(strengthened_review['status'].startswith('PASS_') and
         strengthened_review['primary_sha256'] == sha(strengthened_path) and
         strengthened_review['source_sha256'] == strengthened_record['source_sha256'] and
         strengthened_review['object_sha256'] == strengthened_record['object_sha256'] and
         strengthened_review['official_receipt_sha256'] == strengthened_record['official_receipt_sha256'] and
         strengthened_review['invocation_receipt_sha256'] == strengthened_record['invocation_receipt_sha256'],
         'Exact original independent Joint acceptance chain')
    allowed[strengthened_record['module']] = {
        'source': strengthened_record['source_sha256'], 'object': strengthened_record['object_sha256']}
    need(len(allowed) == 83, 'Exactly83 accepted imports before the TransitionImage theorem')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 84 and inventory['accepted_dependency_modules'] == 83
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['module_count'] == 1 and spec['endpoint_count'] == 4
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 4
         and all(isinstance(e, str) and e and '.' not in e for e in spec['endpoints']), 'Exact compiled TransitionImage source endpoints')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 6143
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
    need(len(inventory['modules']) == 83 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 84 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_joint_wrapper.py.template').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['result_sha256'] == TEMPLATE
         and derivation['exact_inverse'] is True and len(derivation['edits']) == 12,
         'Exact reviewed Joint-to-TransitionImage template derivation')
    inverse = template
    for edit in reversed(derivation['edits']):
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['after_sha256'],
             'Exact inverse intermediate template identity')
        positions = edit['result_positions']
        need(len(positions) == edit['count'] and positions == sorted(set(positions)),
             'Exact inverse occurrence positions')
        for position in reversed(positions):
            need(inverse[position:position + len(edit['new'])] == edit['new'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['old'] + inverse[position + len(edit['new']):]
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['before_sha256'],
             'Exact inverse parent intermediate identity')
    need(inverse == old, 'Controller must exactly invert to the accepted Joint template')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'preservation/metadata_validation_summary.json')
    original_decode = load(INTAKE / 'metadata/original_decode_invocation.json')
    compiled_review = load(INTAKE / 'root_compiled_only_review.json')
    scope_review = load(G / 'independent_scope_template_review.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == ORIGINAL_SOURCE_COMMIT and
         original_report['run_id'] == ORIGINAL_RUN and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and original_report['source_sha256'] == SOURCE and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and original_report['accepted_dependencies'] == 83 and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['original_protected_paths'] == 1566 and
         original_report['actual_compile_protection_entries'] == 1567 and
         original_report['old_inputs_unchanged'] is True and original_report['full_kernel_acceptance'] is False,
         'Original compiled-only report, without official acceptance')
    need(original_readback['status'] == 'PASS_ORIGINAL_COMPILED_ONLY_EVIDENCE_READBACK' and
         original_readback['run_id'] == ORIGINAL_RUN and original_readback['job_id'] == ORIGINAL_JOB and
         original_readback['source_commit'] == original_report['source_commit'] and
         original_readback['source_sha256'] == SOURCE and original_readback['compile_receipt_sha256'] == COMP and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['compiled_only_report_sha256'] == COMPILED_REPORT and
         original_readback['original_protected_paths'] == 1566 and original_readback['actual_protected_paths'] == 1567 and
         original_readback['accepted_dependency_modules'] == 83 and original_readback['logical_module_count'] == 84 and
         original_readback['check_count'] == ORIGINAL_READBACK_CHECK_COUNT and
         original_readback['provider_calls_here'] == original_readback['original_log_decodes_here'] ==
         original_readback['archive_reads_here'] == original_readback['compiler_calls_here'] ==
         original_readback['proof_calls_here'] == original_readback['official_replays'] == 0 and
         original_readback['full_kernel_acceptance'] is False and original_readback['raw_json_reserialized'] is False,
         'Original selected-stdout evidence readback without an archive or proof repetition')
    need(original_decode['status'] == 'PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY' and
         original_decode['run_id'] == ORIGINAL_RUN and original_decode['job_id'] == ORIGINAL_JOB and
         original_decode['source_commit'] == original_report['source_commit'] and
         original_decode['original_decodes'] == 1 and original_decode['old_log_redecoded'] is False and
         original_decode['artifact_downloads'] == original_decode['archive_scans'] ==
         original_decode['compiler_calls'] == original_decode['proof_calls'] == 0 and
         original_decode['exported_bodies'] == 20 and original_decode['roles'] == 23 and
         original_decode['frames'] == ORIGINAL_DECODE_FRAME_COUNT and original_decode['log']['sha256'] == ORIGINAL_STDOUT and
         original_decode['proof_acceptance'] is False,
         'Exact once-only original stdout custody')
    need(compiled_review['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_COMPILE_ACCEPTANCE' and
         compiled_review['custody_commit'] == COMPILED_RESULT_COMMIT and
         compiled_review['custody_manifest_sha256'] == EVIDENCE_MANIFEST and
         compiled_review['source_sha256'] == SOURCE and compiled_review['object_sha256'] == OBJECT and
         compiled_review['object_bytes'] == OBJECT_BYTES and compiled_review['compile_receipt_sha256'] == COMP and
         compiled_review['report_sha256'] == COMPILED_REPORT and
         compiled_review['source_commit'] == original_report['source_commit'] and
         compiled_review['run'] == ORIGINAL_RUN and compiled_review['job'] == ORIGINAL_JOB and
         compiled_review['protected_paths'] == 1567 and
         compiled_review['accepted_imports'] == 83 and compiled_review['closure'] == 84 and
         compiled_review['check_count'] == len(compiled_review['checks']) == ROOT_COMPILED_REVIEW_CHECK_COUNT and
         all(value is True for value in compiled_review['checks'].values()) and
         compiled_review['root_compiler_calls'] == compiled_review['root_checker_calls'] == 0 and
         compiled_review['official_replay'] is False and compiled_review['full_kernel_acceptance'] is False,
         'Independent original compiled-only acceptance')
    need(scope_review['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE' and
         scope_review['scope_sha256'] == SCOPE and scope_review['template_sha256'] == TEMPLATE and
         scope_review['helper_sha256'] == HELPER and scope_review['source_sha256'] == SOURCE and
         scope_review['module_count'] == 1 and scope_review['endpoint_count'] == 4 and
         scope_review['actual_plan_bound'] is False and scope_review['proof_calls'] == 0,
         'Independent inert scope/template review')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 1566, 'All original1566 expectations')
    original_ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    fresh_runtime = D / 'hosted_official_runtime'
    need(str(original_ready) not in original_map and fresh_runtime != original_ready.parent and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'Fresh official runtime is disjoint from every original1566 input and the original READY')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 1567,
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
    for path, value in strengthened['protected_inputs'].items():
        keep(ROOT / path, value)
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    preserved = load(INTAKE / 'compiled_result_manifest.json')
    need(preserved['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         preserved['source_commit'] == ORIGINAL_SOURCE_COMMIT and
         preserved['run_id'] == ORIGINAL_RUN and preserved['job_id'] == ORIGINAL_JOB and
         preserved['raw_json_reserialized'] is False and preserved['original_body_count'] == 20 and
         preserved['source_compile_calls_in_original_run'] == 1 and preserved['official_replays'] == 0 and
         preserved['full_kernel_acceptance'] is False and len(preserved['files']) == ORIGINAL_CUSTODY_ENTRY_COUNT,
         'All original custody files retained without claiming an archive download')
    seen, selected = set(), {}
    for entry in preserved['files']:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and relative.as_posix() == entry['path'] and
             entry['path'] not in seen, 'Canonical unique original preservation path')
        seen.add(entry['path'])
        member = INTAKE / relative
        need(member.stat().st_size == entry['bytes'], 'Original preserved size')
        keep(member, entry['sha256'])
        if len(relative.parts) == 2 and relative.parts[0] == 'original_stdout':
            role = relative.name.split('.')[0]
            need(role not in selected, 'Unique original selected role')
            selected[role] = entry
    records = load(INTAKE / 'metadata/original_stdout_inventory.json')['records']
    need(len(selected) == 20 and len(records) == 23 and
         len({r['role'] for r in records}) == 23, 'All twenty exact bodies and twenty-three original roles')
    present = set()
    absent = set()
    for record in records:
        if record['status'] == 'EXACT_RAW_BYTES':
            need(record['role'] in selected and record['role'] not in present and
                 selected[record['role']]['sha256'] == record['sha256'] and
                 selected[record['role']]['bytes'] == record['bytes'], 'Original raw diagnostic identity')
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
    keep(INTAKE / 'compiled_result_manifest.json', EVIDENCE_MANIFEST)
    keep(INTAKE / 'root_compiled_only_review.json', COMPILED_REVIEW)
    keep(original_ready, ORIGINAL_RUNTIME_READY)
    need(original_ready.stat().st_size == ORIGINAL_READY_BYTES and
         sha(INTAKE / 'original_stdout/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original compile READY retained at its canonical path')
    scope_manifest = load(G / 'history/accepted_scope_preparation/manifest.json')
    need(len(scope_manifest['files']) == 24, 'Every prior scope/template payload retained')
    for identity in scope_manifest['files']:
        relative = identity['path']
        path = Path(relative)
        need(not path.is_absolute() and '..' not in path.parts and path.as_posix() == relative,
             'Canonical original scope preparation path')
        member = G / 'history/accepted_scope_preparation' / path
        need(member.stat().st_size == identity['bytes'], 'Original scope preparation size')
        keep(member, identity['sha256'])
    keep(G / 'history/accepted_scope_preparation/manifest.json', SCOPE_MANIFEST)
    phase_manifest = load(D / 'prepared_source/source_manifest.json')
    need(len(phase_manifest['files']) == 47 and phase_manifest['source_sha256'] == SOURCE and
         phase_manifest['module'] == MOD and
         phase_manifest['module_count'] == 1 and phase_manifest['endpoint_count'] == 4,
         'Exact original48-file compile-preparation scope')
    preparation_paths = set()
    for identity in phase_manifest['files']:
        relative = identity['path']
        path = Path(relative)
        need(not path.is_absolute() and '..' not in path.parts and path.as_posix() == relative and
             relative not in preparation_paths, 'Canonical unique compile-preparation path')
        preparation_paths.add(relative)
        member = D / 'prepared_source' / path
        need(member.stat().st_size == identity['bytes'], 'Original compile preparation size')
        keep(member, identity['sha256'])
    keep(D / 'prepared_source/source_manifest.json', PHASE_MANIFEST)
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
                 D / 'harness/import_inventory.json', D / 'harness/compile_new_module.py', D / 'prepared_source/harness_derivation.json',
                 G / 'source_scope.py.inc', G / 'run_first_replay.py.template', G / 'replay_owned_module.py',
                 G / 'wrapper_derivation.json', G / 'history/accepted_joint_wrapper.py.template', Path(__file__),
                 RC / 'verification.json', RC / 'official_gate/independent_replay_review.json',
                 RC / 'official_gate/run_first_replay.py', D / 'prepared_source/harness/endpoint_plan.json',
                 D / 'hosted_first_compile/compiled_only_report.json',
                 G / 'freezer_derivation.json', G / 'scope_derivation.json',
                 G / 'source_preparation.json', G / 'manifest.json', G / 'actual_inputs.json',
                 G / 'independent_scope_template_review.json',
                 cp, log, snapshot, cp.parent / 'module.olean']:
        keep(path)
    for directory in [D / 'compile_preparation_history', D / 'compile_history',
                      D / 'source_packet', D / 'harness/history', D / 'prepared_source',
                      D / 'hosted_first_compile', G / 'history']:
        for path in sorted(directory.rglob('*')):
            if path.is_file():
                keep(path)
    files = dict(sorted(files.items()))
    allowed = dict(sorted(allowed.items()))
    closure = dict(sorted(closure.items()))
    row = {'name': 'ProfileTransitionImage', 'module': MOD, 'namespace': NS,
           'endpoints': list(spec['endpoints']),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-transition-image-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 4,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileTransitionImage': closure},
            'accepted_import_module_count': 83, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
            'compiled_only_result_commit': COMPILED_RESULT_COMMIT,
            'compiled_only_acceptance_commit': COMPILED_ACCEPTANCE_COMMIT,
            'compiled_only_source_commit': ORIGINAL_SOURCE_COMMIT,
            'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': ORIGINAL_RUN,
            'original_compile_job': ORIGINAL_JOB, 'original_compile_artifact': ORIGINAL_ARTIFACT,
            'original_compile_archive_sha256': ORIGINAL_ARCHIVE_SHA256,
            'original_compile_archive_downloaded': False, 'original_evidence_custody': 'SELECTED_ORIGINAL_STDOUT_BYTES',
            'original_compile_readback_sha256': COMPILED_READBACK,
            'original_compile_evidence_manifest_sha256': EVIDENCE_MANIFEST,
            'original_stdout_sha256': ORIGINAL_STDOUT, 'original_stdout_decode_sha256': DECODE_RECEIPT,
            'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'scope_template_review_sha256': SCOPE_REVIEW,
            'original_prior_workflow_target_calls': 0,
            'observed_target_compilations': 1,
            'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
            'original_runtime_ready_path': str(original_ready.relative_to(ROOT)),
            'fresh_official_runtime_destination': str(fresh_runtime),
            'prior_rc_verification_sha256': RC_REPORT,
            'prior_joint_verification_sha256': JOINT_REPORT,
            'new_profile_transition_image': True, 'chosen_witness_only': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-transition-image-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 4, 'accepted_imports': 83, 'closure_modules': 84,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
