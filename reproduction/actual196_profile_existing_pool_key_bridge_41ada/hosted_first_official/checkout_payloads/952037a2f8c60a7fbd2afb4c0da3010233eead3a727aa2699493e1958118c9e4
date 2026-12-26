#!/usr/bin/env python3
"""Freeze actual ProfileCompactNumericClause compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_compact_numeric_clause/repair1_first_compile'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric'
SOURCE = '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848'
OBJECT = 'bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77'
OBJECT_BYTES = 391976
COMP = 'ddd04bc65345db60bb2411666c61ca28d6cf597fbfe78695d8dcd27b7f7c10d3'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = 'fac8fa5f083995db46b35f37160ee740216269b587109abfd3c620437d3a3b3c'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '4ea0a69fed6abcb1ff861e5c6701b01159cbccdd595306762c4df1113160d105'
INV = '0cfaaecdd695439aefdda4c8c559e448d9198aaa5f50d972c585788c055364ec'
HARNESS = '42762f939bfb50b5583e9ce7166252516eea253448fc1b3ce4dc2a09167a2bc1'
TEMPLATE = '4ec1d4f6db632ab820454cdf6299c87130a0fa2edf9b96cdc11235a235f5d285'
SCOPE = 'bcf068e3bda93dd5a2bdfb832c921f92aad7ac43be545e1cbadf61fd5d3d115d'
COMMIT = '2f9a4c5c3ea80d3c39a87af6c0a4a828012b5f79'
SUBDIR = 'reproduction/actual196_profile_compact_numeric_clause_41ada/hosted_repair1_compile'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '4ea0a69fed6abcb1ff861e5c6701b01159cbccdd595306762c4df1113160d105'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = '958bab65aab73364b959bfbce7e59e20f82f203b145a2dc1e88201a8d218b9a5'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '18ff4ba6f48d83fc0a2785489aced8cc6e46b895a817a65d913daedbb130896f'
EVIDENCE_MANIFEST = '78bb81cdcf2739d579a092451544ddee712dce7ce013e65d4df4078c6a40eeb0'
ROOT_CHECKS = '767f97850c24df928aa733bcc55ba06c03f25afa73e1d4934c9700d279525d49'
DIAGNOSTIC_INVENTORY = 'a75fbdf0938f60000c15d68347651c3d45bc955429091a266a4fa1a85f6f9edf'
ORIGINAL_STDOUT = '27bdd599f564b209fc3ed1857e8e4205696c54a6fef14125d35501fc60360b39'
COMPILED_REVIEW = '95b82b2dacd6123ffc77dd24f7bc4a154f7dc5936cfa39132065140390a14b93'
SCOPE_REVIEW = '4e039989033bec6e5e73888a2fef43445b397a8b55d8bf702317392aa50b2a0b'
PARENT_TEMPLATE = 'f3074339edde79b9f844a13b4ffbcd892642a226a4f8c7a1f81e09a328277f20'
ORIGINAL_RUNTIME_READY = '940a9677bd621ee4ad28ce78038628c0a9bb2c1e057236ed7b04a46b14260594'
SCOPE_MANIFEST = '9ed809a464d5377030109d81a4cdc81d27f1dfe18de0c53f0b21b1d343ed2c39'
INPUTS = '1d9155fab0486f52ff2118c125ccd1c1cf62f1f2828adc0be175ba0c63e0a816'
PHASE_MANIFEST = 'f8bc566062cec5fc705176122d6d09d13fa8e10e3cddefcb75d61f3aeb20431f'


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
    if group == 'characterization':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_SEPARATOR_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Characterization full acceptance')
        primary['plan_sha256'] = row['plan_sha256']
        primary['wrapper_sha256'] = row['wrapper_sha256']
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
                      (G / 'accepted_dependency_contracts.json', '7250eeec277a1c8932bdbf025ca6cdf6f37598a03c2d990a77b3ddd64087742c'),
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
                      (G / 'independent_scope_template_review.json', SCOPE_REVIEW),
                      (G / 'history/accepted_localized_wrapper.py.template', PARENT_TEMPLATE),
                      (G / 'history/accepted_scope_preparation/manifest.json', SCOPE_MANIFEST),
                      (D / 'harness/execution_inputs.json', INPUTS),
                      (D / 'original_hosted_compile_source/source_manifest.json', PHASE_MANIFEST),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'original/native_runtime_ready.json', ORIGINAL_RUNTIME_READY)]:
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
    ancestor_pairs = dict(allowed)
    contracts_path = G / 'accepted_dependency_contracts.json'
    need(sha(contracts_path) == '7250eeec277a1c8932bdbf025ca6cdf6f37598a03c2d990a77b3ddd64087742c',
         'Exact original Compact acceptance contract')
    contracts = json.loads(contracts_path.read_bytes())
    need(contracts['status'] == 'BOUND_ACTUAL_COMPACT_ACCEPTANCE' and
         contracts['module'] == MOD and contracts['source_sha256'] == SOURCE and
         contracts['dependency_count'] == 85 and contracts['target_closure'] == 86 and
         set(contracts['groups']) == {'compact'},
         'Only the genuinely accepted Compact direct parent')
    new_dependency_reports = []
    common = None
    accepted_targets = {}
    for group in ('compact',):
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
             len(report['accepted_module_pins']) == contract['accepted_dependencies'] == 84 and
             len(report['modules']) == 1,
             'Original Compact 1/2 retains every accepted import')
        common_pairs = report['accepted_module_pins']
        need(all(common_pairs.get(name) == pins for name, pins in ancestor_pairs.items()),
             'All seventy-nine historical ancestor identities are preserved')
        if common is None:
            common = dict(common_pairs)
        record = report['modules'][0]
        dependency_module = contract['module']
        need(record['module'] == dependency_module and dependency_module not in common_pairs and
             dependency_module not in accepted_targets and record['endpoints'] == contract['endpoints'] and
             record['source_sha256'] == contract['source_sha256'] and
             record['source_bytes'] == contract['source_bytes'] and
             record['object_sha256'] == contract['object_sha256'] and
             record['object_bytes'] == contract['object_bytes'] and
             record['compile_receipt_sha256'] == contract['compile_receipt_sha256'],
             'Each accepted direct parent contributes exactly its original source/object pair')
        accepted_targets[dependency_module] = {
            'source': record['source_sha256'], 'object': record['object_sha256']}
    need(common is not None and len(common) == 84 and len(accepted_targets) == 1 and
         not set(common).intersection(accepted_targets), 'Exact disjoint parent union')
    allowed = dict(common)
    allowed.update(accepted_targets)
    need(len(allowed) == 85, 'Exact accepted85 source/object union')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 86 and inventory['accepted_dependency_modules'] == 85
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    short_endpoints = ['negative_id_is_signed_negation', 'numeric_clause_length',
                       'numeric_clause_iff', 'checked_certificate_unreachable',
                       'checked_numeric_clause_valid', 'numeric_clause_rejects_reference']
    qualified_endpoints = [NS + '.' + name for name in short_endpoints]
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['source_bytes'] == 12883 and spec['module_count'] == 1 and spec['endpoint_count'] == 6
         and spec['endpoints'] == spec['qualified_endpoints'] == qualified_endpoints
         and spec['direct_imports'] == ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'],
         'Exact six qualified compiler endpoints and sole accepted direct import')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 12883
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
    need(len(inventory['modules']) == 85 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 86 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_localized_wrapper.py.template').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['output_sha256'] == TEMPLATE
         and derivation['exact_inverse'] is True and len(derivation['edits']) == 10,
         'Exact reviewed Localized-to-Numeric template derivation')
    inverse = template
    for edit in reversed(derivation['edits']):
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['after_sha256'],
             'Exact inverse intermediate template identity')
        positions = edit['result_positions']
        need(len(positions) == edit['occurrences'] and positions == sorted(set(positions)),
             'Exact inverse occurrence positions')
        for position in reversed(positions):
            need(inverse[position:position + len(edit['after'])] == edit['after'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['before'] + inverse[position + len(edit['after']):]
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['before_sha256'],
             'Exact inverse parent intermediate identity')
    need(inverse == old, 'Controller must exactly invert to the reviewed Localized template')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    root_checks = load(INTAKE / 'root_checks.json')
    original_diagnostics = load(INTAKE / 'diagnostic_inventory.json')
    compiled_review = load(INTAKE / 'primary.json')
    scope_review = load(G / 'independent_scope_template_review.json')
    need(original_report['schema'] == 'p196-profile-compact-numeric-clause-hosted-compiled-only-v1' and
         original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == '4b9d18f65e7d5fba877bb2990693ba3191549a73' and
         original_report['run_id'] == 51857553506 and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and original_report['source_sha256'] == SOURCE and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and original_report['accepted_dependencies'] == 85 and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['full_kernel_acceptance'] is False and
         original_report['original_protected_paths'] == 1811 and
         original_report['actual_compile_protection_entries'] == 1812 and
         original_report['planned_official_endpoints'] == qualified_endpoints and
         original_report['original_source_boundary'] == 'ORIGINAL_FAILED_SOURCE_AND_FOUR_EDIT_REPAIR_PRESERVED',
         'Original corrected compiled-only report without official acceptance')
    need(compiled_review['schema'] == 'p196-numeric-repair1-original-strict-compilation-root-acceptance-v1' and
         compiled_review['status'] == 'ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING' and
         compiled_review['module'] == MOD and compiled_review['source_commit'] == original_report['source_commit'] and
         compiled_review['run_id'] == 51857553506 and compiled_review['job_id'] == 160324699064 and
         compiled_review['attempt'] == 1 and compiled_review['provider_conclusion'] == 'success' and
         compiled_review['source']['sha256'] == SOURCE and compiled_review['source']['bytes'] == 12883 and
         compiled_review['object']['sha256'] == OBJECT and compiled_review['object']['bytes'] == OBJECT_BYTES and
         compiled_review['compile_receipt']['sha256'] == COMP and
         compiled_review['compiler_log']['sha256'] == sha(log) and
         compiled_review['compiled_only_report']['sha256'] == COMPILED_REPORT and
         compiled_review['compiler_sha256'] == COMPILER and compiled_review['compiler_returncode'] == 0 and
         compiled_review['accepted_dependency_pairs'] == 85 and compiled_review['complete_module_closure'] == 86 and
         compiled_review['original_protected_paths'] == 1811 and compiled_review['compile_protection_entries'] == 1812 and
         compiled_review['exact_before_after_protections'] is True and
         compiled_review['source_object_import_pairs_unchanged'] is True and
         [r['endpoint'] for r in compiled_review['endpoint_compiler_evidence']] == qualified_endpoints and
         compiled_review['strict_root_checks'] == 201 and
         compiled_review['actual_new_target_compilations'] == 1 and
         compiled_review['old_import_compiles'] == compiled_review['old_proof_replays'] ==
         compiled_review['official_kernel_replays'] == compiled_review['fresh_imported_endpoint_audits'] == 0 and
         compiled_review['full_kernel_acceptance'] is False and
         compiled_review['required_official_scope'] ==
             {'same_object': True, 'kernel_replays': 1, 'fresh_endpoint_audits': 6, 'source_recompile': False},
         'Actual Root independent strict-only acceptance and exact remaining same-object scope')
    previous = compiled_review['previous_failed_compile']
    failed = contracts['original_failed_compile']
    need(previous == {
             'source': 'e34091ff807f149b9d3dff9fe177dbdcb018780a',
             'run': 51851469306, 'custody': 'ff57ad0f4de46f7f8b1834693c6d34c8da18220e',
             'source_sha256': '522b592e118dbf29f8a4dec665438206a4f59e3d3e9794cb4b3cf0a83a3b9a55',
             'same_source_retried': False} and
         failed['source_commit'] == previous['source'] and failed['run_id'] == previous['run'] and
         failed['custody_commit'] == previous['custody'] and
         failed['source_sha256'] == previous['source_sha256'] and failed['source_bytes'] == 12766 and
         failed['compiler_calls'] == 1 and failed['status'] == 'COMPILER_ERROR' and
         failed['reviewed_repair_commit'] == 'e6481f77248c68b99803ec784893f253c79df8af',
         'Original different-source compiler failure remains separate from the one repaired-source compilation')
    failure_root = D / 'original_hosted_compile_source'
    need(set(failed['roles']) == {'primary', 'receipt', 'compiler_log', 'source'},
         'Exact four original failed-compile roles')
    for role, entry in failed['roles'].items():
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and
             relative.as_posix() == entry['path'] and relative.parts[0] == 'original_failed_compile',
             'Canonical original failure path')
        path = failure_root / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == entry['bytes'] and
             sha(path) == entry['sha256'], 'Exact retained original failed-compile bytes')
    failed_primary = load(failure_root / failed['roles']['primary']['path'])
    failed_receipt = load(failure_root / failed['roles']['receipt']['path'])
    need(failed_primary['actual_status'] == failed_receipt['status'] == 'COMPILER_ERROR' and
         failed_primary['source_sha256'] == failed_receipt['source_sha256'] == previous['source_sha256'] and
         failed_primary['actual_compiler_calls'] == 1 and failed_primary['same_source_repeat_forbidden'] is True and
         failed_primary['official_replays'] == failed_primary['old_import_compiles'] ==
         failed_primary['old_proof_replays'] == 0 and failed_primary['theorem_acceptance'] is False and
         failed_receipt['returncode'] == 1 and failed_receipt['official_replay'] is False and
         failed_receipt['old_import_build'] is False and failed_receipt['protected_inputs_unchanged'] is True and
         failed_receipt['protected_inputs_before'] == failed_receipt['protected_inputs_after'],
         'Original error custody is not a successful compilation or official replay')
    need(type(root_checks) is list and len(root_checks) == 201 and
         all(type(row) is dict and row.get('pass') is True for row in root_checks),
         'All original Root strict-compilation checks preserved')
    need(compiled_review['original_log']['sha256'] == ORIGINAL_STDOUT and
         compiled_review['original_log']['bytes'] == (INTAKE / 'original_job.log').stat().st_size and
         compiled_review['original_decoder_binding_commit'] == '55bc0fd5bd523b3f77b550e022eb45730a132485' and
         compiled_review['original_decoder_binding_sha256'] ==
             '0114b18d47a8a966aa4e9e3f91009f2f456c47e4a8f7951d2884d64b4c5995f4' and
         compiled_review['original_log_acquisitions'] == compiled_review['original_decoder_invocations'] == 1 and
         compiled_review['decoded_frames'] == 1319 and compiled_review['decoded_original_bodies'] == 20 and
         compiled_review['artifact_downloads'] == compiled_review['archive_reads'] == 0,
         'Original once-only stdout custody accepted by Root; no new original intake')
    need(original_diagnostics['status'] == 'PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY' and
         original_diagnostics['frames'] == 1319 and len(original_diagnostics['records']) == 23 and
         original_diagnostics['diagnostic_begin']['schema'] ==
             'p196-profile-compact-numeric-clause-repair1-owned-original-stage-stdout-v1' and
         original_diagnostics['diagnostic_begin']['files_planned'] == 23 and
         original_diagnostics['diagnostic_end']['files_exported'] == 20 and
         original_diagnostics['diagnostic_end']['file_records'] == original_diagnostics['records'] and
         all(original_diagnostics['diagnostic_begin'][key] == 0 for key in
             ('compiler_calls', 'checker_calls', 'controls', 'git_writes', 'network_calls',
              'proof_calls', 'queries', 'restoration_calls')),
         'Exact retained diagnostic inventory and original read-only producer')
    need(scope_review['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE' and
         scope_review['scope_sha256'] == SCOPE and scope_review['template_sha256'] == TEMPLATE and
         scope_review['helper_sha256'] == HELPER and scope_review['source_sha256'] == SOURCE and
         scope_review['endpoint_plan_sha256'] == SPLAN and scope_review['inventory_sha256'] == INV and
         scope_review['module_count'] == 1 and scope_review['endpoint_count'] == 6 and
         scope_review['accepted_dependencies'] == 85 and scope_review['target_closure'] == 86 and
         scope_review['actual_plan_bound'] is False and scope_review['proof_calls'] == 0,
         'Independent inert scope/template review')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 1811, 'All original1811 expectations')
    original_ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    fresh_runtime = D / 'hosted_official_runtime'
    need(str(original_ready) not in original_map and fresh_runtime != original_ready.parent and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'Fresh official runtime is disjoint from every original1811 input and the original READY')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 1812,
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
    need(preserved['schema'] == 'p196-numeric-repair1-original-compile-custody-manifest-v1' and
         preserved['status'] == 'ORIGINAL_STRICT_COMPILATION_PRESERVED_OFFICIAL_PENDING' and
         preserved['source_commit'] == '4b9d18f65e7d5fba877bb2990693ba3191549a73' and
         preserved['run_id'] == 51857553506 and preserved['job_id'] == 160324699064 and
         preserved['original_log_acquisitions'] == preserved['original_decoder_invocations'] == 1 and
         preserved['artifact_downloads'] == preserved['old_proof_replays'] == 0 and len(preserved['files']) == 27,
         'All twenty-eight original custody files including actual Root acceptance')
    seen, selected = set(), {}
    for entry in preserved['files']:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and relative.as_posix() == entry['path'] and
             entry['path'] not in seen, 'Canonical unique original preservation path')
        seen.add(entry['path'])
        member = INTAKE / relative
        need(member.stat().st_size == entry['bytes'], 'Original preserved size')
        keep(member, entry['sha256'])
        if len(relative.parts) == 2 and relative.parts[0] == 'original':
            role = relative.name.split('.')[0]
            need(role not in selected, 'Unique original selected role')
            selected[role] = entry
    records = original_diagnostics['records']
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
    keep(INTAKE / 'source_manifest.json', EVIDENCE_MANIFEST)
    keep(INTAKE / 'primary.json', COMPILED_REVIEW)
    keep(original_ready, ORIGINAL_RUNTIME_READY)
    need(original_ready.stat().st_size == 4083 and
         sha(INTAKE / 'original/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original first-compile READY retained at its canonical path')
    for manifest_root, manifest_name, manifest_sha, count in [
            (G / 'history/accepted_scope_preparation', 'manifest.json', SCOPE_MANIFEST, 21),
            (D / 'original_hosted_compile_source', 'source_manifest.json', PHASE_MANIFEST, 123)]:
        original_manifest = load(manifest_root / manifest_name)
        need(len(original_manifest['files']) == count, 'Complete original source-preparation inventory')
        if manifest_root == D / 'original_hosted_compile_source':
            need(original_manifest['schema'] == 'p196-hosted-profile-compact-numeric-clause-source-manifest-v1' and
                 original_manifest['status'] == 'SOURCE_ONLY_REPAIR1_COMPILE_PENDING_INDEPENDENT_REVIEW' and
                 original_manifest['source_sha256'] == SOURCE and original_manifest['source_bytes'] == 12883 and
                 original_manifest['original_parent'] == '5a79a51880e2a192ddcee384c110c2b4b5e99792' and
                 original_manifest['source_repair_commit'] == '0516d5ed514cae49e532832f4548c7082d877d0b' and
                 original_manifest['source_review_sha256'] == SOURCE_REVIEW,
                 'Exact original repaired-source manifest schema; closure and protection counts checked in original inventories')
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
                 G / 'wrapper_derivation.json', G / 'history/accepted_localized_wrapper.py.template', Path(__file__),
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
    row = {'name': 'ProfileCompactNumericClause', 'module': MOD, 'namespace': NS,
           'endpoints': list(short_endpoints),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-compact-numeric-clause-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 6,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileCompactNumericClause': closure},
            'accepted_import_module_count': 85, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
            'compiled_only_result_commit': '0344d28146841fdbdbfd4bf0184c7dcf63617e8f',
            'compiled_only_acceptance_commit': '0344d28146841fdbdbfd4bf0184c7dcf63617e8f',
            'compiled_only_source_commit': '4b9d18f65e7d5fba877bb2990693ba3191549a73',
            'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51857553506,
            'original_compile_job': 160324699064, 'original_compile_artifact': 17876283620,
            'original_compile_archive_sha256': 'fff7cbf4c0c7edbacb8b26871920a8d82eab7af64ea109423dec6334ee664a03',
            'original_compile_archive_downloaded': False, 'original_evidence_custody': 'SELECTED_ORIGINAL_STDOUT_BYTES',
            'original_root_checks_sha256': ROOT_CHECKS,
            'original_compile_evidence_manifest_sha256': EVIDENCE_MANIFEST,
            'original_stdout_sha256': ORIGINAL_STDOUT, 'original_diagnostic_inventory_sha256': DIAGNOSTIC_INVENTORY,
            'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'scope_template_review_sha256': SCOPE_REVIEW,
            'global_target_compile_ordinal': 2, 'original_compile_attempt': 1,
            'previous_failed_compile': previous, 'same_failed_source_retried': False,
            'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
            'original_runtime_ready_path': str(original_ready.relative_to(ROOT)),
            'fresh_official_runtime_destination': str(fresh_runtime),
            'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_compact_numeric_clause': True, 'chosen_witness_only': True,
            'candidate_cut_support_required': True, 'both_native_transition_columns_preserved': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-compact-numeric-clause-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 6, 'accepted_imports': 85, 'closure_modules': 86,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
