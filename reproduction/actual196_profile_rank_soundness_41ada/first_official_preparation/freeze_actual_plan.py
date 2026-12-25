#!/usr/bin/env python3
"""Freeze actual ProfileRankSoundness compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_rank_soundness/first_compile'
RC = ROOT / 'profile_rc_least_witness'
INTAKE = D / 'original_compile_intake'
REVERSE = ROOT / 'collector_reverse_correspondence'
PROFILE = ROOT / 'inactive_tail_concrete_witness'
NATIVE = ROOT / 'inactive_tail_canonicalization/native_witness'
G = D / 'official_gate'
OLD = ROOT / 'inactive_tail_canonicalization'
BRIDGE_ROOT = ROOT / 'anchored_reachable_constructor'
REACH = ROOT / 'anchored_reachable_normalization'
A = ROOT / 'anchored_successor_normalization'
B = A / 'native/lean'
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness'
SOURCE = '273cd6adcdad1ceb9dbf75d4834998d6422757011621a0e611b613490a6cb059'
OBJECT = 'df60ca48a7852a4ab5520d4792a1cc6886034a5dc302dc0578fb38321383166a'
OBJECT_BYTES = 92000
COMP = '71cadbd6cd5c3aec1f2235024030fc869434591fe0261ca27038d963f94e3c66'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = '15de2bad1dcb9657db30a941a1fb77ae334214b4e65d27fca4aa933af89ac553'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '517a3fa24a4a324505011b0a29c86981f8a2ab8ef2d461f261475c432177beca'
INV = '3517b0655d500bcf2d0b462a49cf8d6b2c849463d564bfbf9805bbeae66c8192'
HARNESS = '2172cd8dda7e068f395c8b1ef7f454f4a74665635aa70d412061e08f79abc111'
TEMPLATE = 'c0e8be05705bfab5c8e1c0d04703af19fe43a5b8ca4b0280bbb897781b689848'
SCOPE = 'ad8e57e8f975a43e7e02b625c0e985ce23d6b8878f6449e86c6680f7fad9b2c8'
COMMIT = '7d2fa2c064c4f7082c0c0a1454931c265c4205dc'
SUBDIR = 'reproduction/actual196_profile_rank_soundness_41ada/first_compile_preparation'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '91c2a0f70952657b30ef91636708e56b5ee9102ab68db714943fce32109c62cf'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = 'f1c346135668c110b7ef38e45ba9a14ec753fe304201a66a6a91f9f5d35b0d4d'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '711deaaf97d659ae14f9f31f14241715c338494fc3ddc27af20a935693ea396d'
MEMBER_INVENTORY = 'b2f1ba89e2889eca7d9370a36b6e2e05fcd8eec82804ffdd8fd4c60e1a9ea270'
INTAKE_READBACK = '45f69a3880f2194eb5a97aeb21b7f7407395f76a32c34b8047771ab608e4813d'
INTAKE_RECEIPT = '66d9a47d8e8c68f88225eab1ed10facf88df4c34e1d998dfa544c345c276d333'
ARCHIVE = '0620b474485c02356d4f4eca0718a79f1a724e8f40fef35eaa2ffc6ba8c6156e'
INTAKE_REVIEW = 'f345c01fc4d6f8afd139f679b0eced9635b84e14a05d10291663765f70557957'
PARENTWRAPPER = 'f0fe4c413ffef8a0e6974a3471886f596234562d092476f09993f4c7fd242277'
CUSTODY_MANIFEST = 'a6d9be51786d99d6ddbc77c0764624a99f8e888b7d68f20f9556c92586c710fa'
ORIGINAL_RUNTIME_READY = 'a44e3977b965738a1e6634c8e94c863183d35771e8f1889b8ca9fba7d07a6a7c'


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
                      (ROOT / 'profile_rank_soundness/source_packet/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'original/carrier_directory.json', MEMBER_INVENTORY),
                      (INTAKE / 'compiled_only_result.json', INTAKE_READBACK),
                      (INTAKE / 'original/execution_receipt.json', INTAKE_RECEIPT),
                      (INTAKE / 'original/original_artifact.zip', ARCHIVE),
                      (INTAKE / 'root_compiled_only_review.json', INTAKE_REVIEW),
                      (INTAKE / 'result_manifest.json', CUSTODY_MANIFEST),
                      (G / 'history/accepted_route/run_first_replay.py', PARENTWRAPPER),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY)]:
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
    need(len(allowed) == 79, 'Exactly79 accepted imports before the new RankSoundness theorem')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 80 and inventory['accepted_dependency_modules'] == 79
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['module_count'] == 1 and spec['endpoint_count'] == 3
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 3
         and all(isinstance(e, str) and e and '.' not in e for e in spec['endpoints']), 'Exact compiled Rank source endpoints')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 4286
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
         and cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] <= 1200,
         'Original strict compile scope and limits')
    need(len(inventory['modules']) == 79 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 80 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_route/run_first_replay.py').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_identity']['sha256'] == PARENTWRAPPER and
         derivation['output_identity']['sha256'] == TEMPLATE and
         derivation['operation_count'] == len(derivation['operations']) == 16,
         'Exact controller derivation pins')
    inverse = template
    for edit in reversed(derivation['operations']):
        need(len(edit['result_positions']) == edit['occurrences'], 'Complete inverse occurrence positions')
        for position in reversed(edit['result_positions']):
            need(inverse[position:position + len(edit['after'])] == edit['after'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['before'] + inverse[position + len(edit['after']):]
    need(inverse == old and sha(G / 'history/accepted_route/run_first_replay.py') == PARENTWRAPPER,
         'Controller must exactly invert to accepted Route source')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'compiled_only_result.json')
    original_intake = load(INTAKE / 'original/execution_receipt.json')
    root_review = load(INTAKE / 'root_compiled_only_review.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == 'c46d2e4fabb67021b0a385d112df08f75a30d79b' and
         original_report['run_id'] == 51777327965 and original_report['run_attempt'] == 1 and
         original_report['module'] == MOD and original_report['source_sha256'] == SOURCE and
         original_report['compile_receipt_sha256'] == COMP and
         original_report['harness_sha256'] == HARNESS and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and
         original_report['planned_official_endpoints'] == [NS + '.' + e for e in spec['endpoints']] and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['accepted_dependencies'] == 79 and
         original_report['original_protected_paths'] == 819 and
         original_report['actual_compile_protection_entries'] == 820 and
         original_report['old_inputs_unchanged'] is True and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['full_kernel_acceptance'] is False, 'Original actual compiled-only report')
    need(original_readback['status'] == 'COMPILED_ONLY_ORIGINAL_BYTES_PRESERVED_OFFICIAL_PENDING' and
         original_readback['run_id'] == 51777327965 and original_readback['job_id'] == 160068396889 and
         original_readback['source_commit'] == original_report['source_commit'] and
         original_readback['compile_receipt_sha256'] == COMP and
         original_readback['compiled_only_report_sha256'] == COMPILED_REPORT and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['original_820_unchanged'] is True and
         original_readback['official_acceptance'] is False and
         original_readback['original_archive']['artifact_id'] == 17845905222 and
         original_readback['original_archive']['bytes'] == 1986805 and
         original_readback['original_archive']['sha256'] == ARCHIVE and
         original_readback['original_archive']['members'] == 270,
         'Original bounded byte custody, without official acceptance')
    need(original_intake['status'] == 'PASS_ORIGINAL_RANK_COMPILE_BYTE_EXPORT_ONLY' and
         original_intake['carrier_run'] == 51777327965 and original_intake['carrier_job'] == 160068396889 and
         original_intake['carrier_source'] == original_report['source_commit'] and
         original_intake['carrier_artifact'] == 17845905222 and
         original_intake['carrier_bytes'] == 1986805 and original_intake['carrier_sha256'] == ARCHIVE and
         original_intake['carrier_files'] == 270 and original_intake['carrier_downloads'] ==
         original_intake['carrier_directory_reads'] == 1 and original_intake['selected_member_reads'] == 3 and
         original_intake['prior_stdout_bodies_metadata_checked'] == 17 and
         original_intake['prior_stdout_body_reads'] == original_intake['compiler_calls'] ==
         original_intake['checker_calls'] == original_intake['proof_calls'] ==
         original_intake['control_calls'] == original_intake['reader_reruns'] == 0 and
         original_intake['compiled_only_byte_binding']['original_compiler_status'] == 'COMPILER_SUCCESS' and
         original_intake['compiled_only_byte_binding']['compile_receipt_sha256'] == COMP and
         original_intake['compiled_only_byte_binding']['object_sha256'] == OBJECT and
         original_intake['compiled_only_byte_binding']['object_bytes'] == OBJECT_BYTES and
         original_intake['compiled_only_byte_binding']['official_acceptance'] is False,
         'One original artifact custody operation; prior stdout bodies were not reread')
    need(root_review['status'] == 'ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING' and
         root_review['reviewed_commit'] == '8b46180e5f71f573aeebf518ccb4003f1c915a0a' and
         root_review['module'] == MOD and root_review['source']['sha256'] == SOURCE and
         root_review['source']['bytes'] == 4286 and
         root_review['object']['sha256'] == OBJECT and root_review['object']['bytes'] == OBJECT_BYTES and
         root_review['compile_receipt']['sha256'] == COMP and
         root_review['compiled_only_report']['sha256'] == COMPILED_REPORT and
         root_review['endpoints'] == [NS + '.' + e for e in spec['endpoints']] and
         root_review['accepted_dependencies'] == 79 and root_review['complete_closure'] == 80 and
         root_review['protected_inputs'] == 820 and root_review['protected_before_after_exact'] is True and
         root_review['all79_original_source_object_pairs_match'] is True and
         root_review['all_checks_passed'] is True and
         root_review['verification_boundary']['official_replays'] ==
         root_review['verification_boundary']['fresh_imported_axiom_audits'] == 0 and
         root_review['verification_boundary']['full_kernel_acceptance'] is False,
         'Independent acceptance of original compiled bytes only')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 819, 'All original819 expectations')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 820,
         'The exact complete original compile-time map, without projection')
    fresh_runtime = D / 'hosted_official_runtime'
    need(fresh_runtime != D / 'hosted_runtime' and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'New official runtime output must be disjoint from every original compile-time pin')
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
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    members = load(INTAKE / 'original/carrier_directory.json')
    need(members['carrier_artifact'] == 17845905222 and members['carrier_sha256'] == ARCHIVE and
         members['complete_original_zip_sha256'] == ARCHIVE and len(members['files']) == 270 and
         members['nested_original_archive_reads'] == 0, 'Original270 directory metadata and full ZIP custody')
    seen = set()
    for entry in members['files']:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and relative.as_posix() == entry['path'] and
             entry['path'] not in seen and type(entry['bytes']) is int and entry['bytes'] >= 0 and
             type(entry['crc32']) is int and 0 <= entry['crc32'] <= 0xffffffff,
             'Canonical unique original archive directory metadata')
        seen.add(entry['path'])
    custody_manifest = load(INTAKE / 'result_manifest.json')
    need(custody_manifest['status'] == 'COMPILED_ONLY_CUSTODY_NO_OFFICIAL_ACCEPTANCE' and
         custody_manifest['original_compile_source'] == 'c46d2e4fabb67021b0a385d112df08f75a30d79b' and
         custody_manifest['original_export_source'] == 'd657a4a7971181f85bd9d90823da8e3952566003' and
         custody_manifest['original_archive_members'] == 270 and
         custody_manifest['original_member_decompressions'] == 3 and
         custody_manifest['old_stdout_member_decompressions'] ==
         custody_manifest['official_replays'] == custody_manifest['compiler_calls'] == 0 and
         len(custody_manifest['files']) == 36, 'All original37 custody files, including the full raw ZIP')
    seen_custody = set()
    for entry in custody_manifest['files']:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and relative.as_posix() == entry['path'] and
             entry['path'] not in seen_custody and type(entry['bytes']) is int and entry['bytes'] >= 0,
             'Canonical unique original custody file')
        seen_custody.add(entry['path'])
        preserved = INTAKE / relative
        need(preserved.stat().st_size == entry['bytes'], 'Original custody file size')
        keep(preserved, entry['sha256'])
    keep(INTAKE / 'result_manifest.json', CUSTODY_MANIFEST)
    keep(INTAKE / 'root_compiled_only_review.json', INTAKE_REVIEW)
    keep(D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY)
    need(sha(INTAKE / 'prior_stdout/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original runtime marker is the exact retained original stdout body')
    for module in closure:
        sp = B.joinpath(*module.split('.')).with_suffix('.lean')
        keep(sp)
        keep(sp.with_suffix('.olean'))
    for path in [REVERSE / 'verification.json', PROFILE / 'verification.json', NATIVE / 'verification.json', NATIVE / 'import_recovery/accepted_imports_restoration.json',
                 PROFILE / 'import_recovery/independent_source_review.json', D / 'source_api_review.json',
                 OLD / 'verification.json', BRIDGE_ROOT / 'verification.json', REACH / 'verification.json', A / 'verification.json',
                 PROFILE / 'import_recovery/accepted_imports_restoration.json', D / 'first_compile_installation.json',
                 D / 'harness/execution_inputs.json', D / 'harness/endpoint_plan.json', D / 'first_compile_operations_review.json',
                 REVERSE / 'official_gate/independent_replay_review.json', D / 'harness/endpoint_plan.json',
                 D / 'harness/import_inventory.json', D / 'harness/compile_new_module.py', D / 'prepared_source/derivation.json',
                 G / 'source_scope.py.inc', G / 'run_first_replay.py.template', G / 'replay_owned_module.py',
                 G / 'wrapper_derivation.json', G / 'history/accepted_route/run_first_replay.py', Path(__file__),
                 RC / 'verification.json', RC / 'official_gate/independent_replay_review.json',
                 RC / 'official_gate/run_first_replay.py', ROOT / 'profile_rank_soundness/source_packet/endpoint_plan.json',
                 D / 'hosted_first_compile/compiled_only_report.json',
                 G / 'freezer_derivation.json', G / 'scope_derivation.json',
                 G / 'source_preparation.json', G / 'manifest.json',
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
    row = {'name': 'ProfileRankSoundness', 'module': MOD, 'namespace': NS,
           'endpoints': list(spec['endpoints']),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-rank-soundness-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 3,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileRankSoundness': closure},
            'accepted_import_module_count': 79, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
            'compiled_only_result_commit': '8b46180e5f71f573aeebf518ccb4003f1c915a0a',
             'compiled_only_source_commit': 'c46d2e4fabb67021b0a385d112df08f75a30d79b',
             'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51777327965,
             'original_compile_artifact': 17845905222, 'original_compile_archive_sha256': ARCHIVE,
             'original_compile_readback_sha256': INTAKE_READBACK,
             'compiled_only_independent_review_sha256': INTAKE_REVIEW,
             'original_custody_manifest_sha256': CUSTODY_MANIFEST,
             'new_official_runtime_destination': str(fresh_runtime.relative_to(ROOT)),
             'original_runtime_ready_preserved': True,
             'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
             'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_rank_soundness': True, 'conditional_ranked_support_only': True,
            'new_DFA_existence_asserted': False, 'native_rank_encoding_asserted': False,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-rank-soundness-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 3, 'accepted_imports': 79, 'closure_modules': 80,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
