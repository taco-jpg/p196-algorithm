#!/usr/bin/env python3
"""Freeze actual ProfileReachLoopCut compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_reach_loop_cut/first_compile'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.ReachDepth.LoopCut'
SOURCE = '1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f'
OBJECT = 'e2bcac1c221f3f6fd4964c8d52ba0a26aaf540759f19fff02fe516923255b481'
OBJECT_BYTES = 182928
COMP = 'a117349a735a75a8c21f4bbb1225a2eeba6ca2e75bce5f7b190a5c76f5ced528'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = '28cb92808337289b8a354643b2afca7072f63650fae865807f8eddf69a5ac3eb'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '52d15923aad2d2ab5b123f16d9400758ff8f8de83620e63d32d25d11f1b307a9'
INV = '33f4445717c2db1427217d6235185b51052fb33a3bcbebcfcb9b255fceb02e25'
HARNESS = 'e01381ee9a6aa2e61b3aef99285299c72916f7effb1c8f31eb4842e530d8ad5d'
TEMPLATE = '525ae18630ff7baef4c5875355bd6ba05e75ad919662fdadd95538fbb445d7c0'
SCOPE = '071b52fb4e94a0ee11a9f022c9cd7d0d7f17aaee17f4ff3fbf3b687833a7fff3'
COMMIT = 'd308d1e8c7bdcdc50354444531f1c904cf64d94f'
SUBDIR = 'reproduction/actual196_profile_reach_loop_cut_41ada/first_compile_preparation'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '52d15923aad2d2ab5b123f16d9400758ff8f8de83620e63d32d25d11f1b307a9'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = '5be0504d7fdc3b1280c0aaad54b08a81659f1ae4edb7e8e56558358061c1439a'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '8a4985a1912275c389d34a1bc1d7dff9064ed3d1180b02fd79e3b4cd82e8f4f2'
EVIDENCE_MANIFEST = 'def20aefac23068b952d55380ed9401b13903c67e96e2f53625e65be1d14cb48'
COMPILED_READBACK = '07fbe37929d1331737c7567d3f187d4b1c8ac7d3f682b6eeae68c42dcd50ec8f'
DECODE_RECEIPT = '9bb5cba2903d137b70a5b2e99ae4be4413bad63c1a59192e9e5a00430ba74686'
ORIGINAL_STDOUT = 'c731a3618e69b517989dded74399652d712fdc697f61f954e8d22125a2cc4f3e'
COMPILED_REVIEW = '8fe78bd9464c5fb0a864dd32ad74b4d7084972e054a498be022a509f43c1a513'
SCOPE_REVIEW = 'b712d8904287a13a1a29cc093d57f79d19becc96d14c7a97507b9ab3003757a5'
PARENT_TEMPLATE = '2373cd0ff44eed254cc717b1171f5b67a0a1c8f17bcd5dcdeb2f0149352ed6b2'
ORIGINAL_RUNTIME_READY = '848cd133ad08c6d16084798a208a687261a665f102573422acf31e26d21efafe'
OLD_FAILURE = '6e7af923209ee8f7428966e5cf7f68cb562c2344f1f48e87c85961e25ea6dab0'
OLD_RESTORATION_FAILURE = 'a8b9973179418efac37571829782e26a068af7bd6c77f9055ee9cd8013e5dc85'
OLD_OBSERVATION = '25245a9a9f98977c6357a95e2b7e300872d80937868faede2ea7b5b87266537a'
DEPTH_REPORT = 'df0d4cd3df0df952bf8005004ec6c8793e8e9788ac6937ed1d84ca893319d4cb'
SCOPE_MANIFEST = '68435ac0b5b1f7374b5e48ce774e0f606315616b0f01eddd121c0c9d3317d306'
INPUTS = '03491d3cff74d04d8e8f75fc1fc9836138dcaa9b8024e20cd3725beda38fb4b1'
PHASE_MANIFEST = '5fc8ff2773e6f81a2c7eacb9ee5a38f1601252b6824ec291be5b6ba316b28850'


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
                      (D / 'prepared_source/harness/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'actual_dependency_evidence/depth/primary.json', DEPTH_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'compiled_result_manifest.json', EVIDENCE_MANIFEST),
                      (INTAKE / 'preservation/metadata_validation_summary.json', COMPILED_READBACK),
                      (INTAKE / 'metadata/original_decode_invocation.json', DECODE_RECEIPT),
                      (INTAKE / 'provider/original_job.log', ORIGINAL_STDOUT),
                      (INTAKE / 'root_compiled_only_review.json', COMPILED_REVIEW),
                      (G / 'independent_scope_template_review.json', SCOPE_REVIEW),
                      (G / 'history/accepted_depth_wrapper.py.template', PARENT_TEMPLATE),
                      (G / 'history/accepted_scope_preparation/manifest.json', SCOPE_MANIFEST),
                      (D / 'harness/execution_inputs.json', INPUTS),
                      (D / 'prepared_source/source_manifest.json', PHASE_MANIFEST),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'original_stdout/native_runtime_ready.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'history/original_zero_compiler_failure_51802359926/coordinator_failure.json', OLD_FAILURE),
                      (INTAKE / 'history/original_zero_compiler_failure_51802359926/restoration_failure.json', OLD_RESTORATION_FAILURE),
                      (INTAKE / 'history/original_zero_compiler_failure_51802359926/observation.json', OLD_OBSERVATION)]:
        need(sha(path) == pin, 'Pinned preparation input changed: ' + str(path))
    bridge, reachable, anchored = load(BRIDGE_ROOT / 'verification.json'), load(REACH / 'verification.json'), load(A / 'verification.json')
    inactive = load(OLD / 'verification.json')
    recovery = load(NATIVE / 'import_recovery/accepted_imports_restoration.json')
    native = load(NATIVE / 'verification.json')
    profile = load(PROFILE / 'verification.json')
    reverse = load(REVERSE / 'verification.json')
    extra = load(PROFILE / 'import_recovery/accepted_imports_restoration.json')
    rc = load(RC / 'verification.json')
    depth = load(D / 'actual_dependency_evidence/depth/primary.json')
    for report, count, endpoints in [(bridge, 1, 3), (reachable, 3, 7), (anchored, 4, 16), (inactive, 1, 14), (native, 1, 5), (profile, 1, 9), (reverse, 1, 4), (rc, 1, 8), (depth, 1, 8)]:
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
    need(len(allowed) == 79 and allowed == depth['accepted_module_pins'],
         'Exactly79 accepted imports retained by ReachDepth')
    for record in depth['modules']:
        need(record['module'] not in allowed, 'ReachDepth target is a separate accepted input')
        allowed[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(allowed) == 80, 'Exactly80 accepted imports before the LoopCut theorem')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 81 and inventory['accepted_dependency_modules'] == 80
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['module_count'] == 1 and spec['endpoint_count'] == 1
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 1
         and all(isinstance(e, str) and e and '.' not in e for e in spec['endpoints']), 'Exact compiled LoopCut source endpoint')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 3167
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
    need(len(inventory['modules']) == 80 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 81 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_depth_wrapper.py.template').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['derived_sha256'] == TEMPLATE
         and derivation['inverse_exact'] is True and len(derivation['edits']) == 11,
         'Exact reviewed Depth-to-LoopCut template derivation')
    inverse = template
    for edit in reversed(derivation['edits']):
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['after_sha256'],
             'Exact inverse intermediate template identity')
        positions = edit['offsets']
        need(len(positions) == edit['count'] and positions == sorted(set(positions)),
             'Exact inverse occurrence positions')
        for position in reversed(positions):
            need(inverse[position:position + len(edit['new'])] == edit['new'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['old'] + inverse[position + len(edit['new']):]
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['before_sha256'],
             'Exact inverse parent intermediate identity')
    need(inverse == old, 'Controller must exactly invert to the accepted Depth template')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'preservation/metadata_validation_summary.json')
    original_decode = load(INTAKE / 'metadata/original_decode_invocation.json')
    compiled_review = load(INTAKE / 'root_compiled_only_review.json')
    scope_review = load(G / 'independent_scope_template_review.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == '714b5048370f5c398219e8b9694756343d82e19f' and
         original_report['run_id'] == 51808834293 and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and original_report['source_sha256'] == SOURCE and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and original_report['accepted_dependencies'] == 80 and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['original_protected_paths'] == 1040 and
         original_report['actual_compile_protection_entries'] == 1041 and
         original_report['old_inputs_unchanged'] is True and original_report['full_kernel_acceptance'] is False,
         'Original compiled-only report, without official acceptance')
    need(original_readback['status'] == 'PASS_ORIGINAL_COMPILED_ONLY_EVIDENCE_READBACK' and
         original_readback['run_id'] == 51808834293 and original_readback['job_id'] == 160168863006 and
         original_readback['source_commit'] == original_report['source_commit'] and
         original_readback['source_sha256'] == SOURCE and original_readback['compile_receipt_sha256'] == COMP and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['compiled_only_report_sha256'] == COMPILED_REPORT and
         original_readback['original_protected_paths'] == 1040 and original_readback['actual_protected_paths'] == 1041 and
         original_readback['accepted_dependency_modules'] == 80 and original_readback['logical_module_count'] == 81 and
         original_readback['check_count'] == 4504 and
         original_readback['provider_calls_here'] == original_readback['original_log_decodes_here'] ==
         original_readback['archive_reads_here'] == original_readback['compiler_calls_here'] ==
         original_readback['proof_calls_here'] == original_readback['official_replays'] == 0 and
         original_readback['full_kernel_acceptance'] is False and original_readback['raw_json_reserialized'] is False,
         'Original selected-stdout evidence readback without an archive or proof repetition')
    need(original_decode['status'] == 'PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY' and
         original_decode['run_id'] == 51808834293 and original_decode['job_id'] == 160168863006 and
         original_decode['source_commit'] == original_report['source_commit'] and
         original_decode['original_decodes'] == 1 and original_decode['old_log_redecoded'] is False and
         original_decode['artifact_downloads'] == original_decode['archive_scans'] ==
         original_decode['compiler_calls'] == original_decode['proof_calls'] == 0 and
         original_decode['exported_bodies'] == 20 and original_decode['roles'] == 23 and
         original_decode['frames'] == 763 and original_decode['log']['sha256'] == ORIGINAL_STDOUT and
         original_decode['proof_acceptance'] is False,
         'Exact once-only original stdout custody')
    need(compiled_review['status'] == 'PASS_ORIGINAL_STRICT_COMPILE_ONLY' and
         compiled_review['custody_commit'] == 'efbea1fff78df79778657881dd43ae1d9057a5ca' and
         compiled_review['custody_manifest_sha256'] == EVIDENCE_MANIFEST and
         compiled_review['source_sha256'] == SOURCE and compiled_review['object_sha256'] == OBJECT and
         compiled_review['object_bytes'] == OBJECT_BYTES and compiled_review['compile_receipt_sha256'] == COMP and
         compiled_review['report_sha256'] == COMPILED_REPORT and
         compiled_review['source_commit'] == original_report['source_commit'] and
         compiled_review['run'] == 51808834293 and compiled_review['job'] == 160168863006 and
         compiled_review['protected_paths'] == 1041 and
         compiled_review['accepted_imports'] == 80 and compiled_review['closure'] == 81 and
         compiled_review['check_count'] == len(compiled_review['checks']) == 21 and
         all(value is True for value in compiled_review['checks'].values()) and
         compiled_review['root_compiler_calls'] == compiled_review['root_checker_calls'] == 0 and
         compiled_review['official_replay'] == 'PENDING' and compiled_review['full_kernel_acceptance'] is False,
         'Independent original compiled-only acceptance')
    need(scope_review['status'] == 'PASS_PROFILE_REACH_LOOP_CUT_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE' and
         scope_review['scope_sha256'] == SCOPE and scope_review['wrapper_template_sha256'] == TEMPLATE and
         scope_review['helper_sha256'] == HELPER and scope_review['source_sha256'] == SOURCE and
         scope_review['module_count'] == 1 and scope_review['endpoint_count'] == 1 and
         scope_review['actual_plan_bound'] is False and scope_review['proof_calls'] == 0,
         'Independent inert scope/template review')
    old_failure = load(INTAKE / 'history/original_zero_compiler_failure_51802359926/coordinator_failure.json')
    old_restoration_failure = load(INTAKE / 'history/original_zero_compiler_failure_51802359926/restoration_failure.json')
    old_observation = load(INTAKE / 'history/original_zero_compiler_failure_51802359926/observation.json')
    need(old_failure['status'] == 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW' and
         old_failure['phase'] == 'EXACT_INPUT_RESTORATION' and
         old_failure['compile_helper_invocations'] == old_failure['official_replays'] ==
         old_failure['old_import_compiles'] == old_failure['old_proof_replays'] == 0 and
         old_failure['http_status'] is None and old_failure['no_automatic_retry'] is True,
         'Original precompile failure remains failed with zero target invocations')
    need(old_restoration_failure['status'] == 'RESTORATION_INCOMPLETE' and
         old_restoration_failure['error_class'] == 'RemoteDisconnected' and
         old_restoration_failure['p196_compilations'] == old_restoration_failure['p196_replays'] == 0 and
         old_observation['source_commit'] == '5ddab9c9464f83e1612adf068836af41720f0976' and
         old_observation['run_id'] == 51802359926 and old_observation['job_id'] == 160148281629 and
         old_observation['original_new_target_compilations'] == old_observation['original_official_replays'] == 0 and
         old_observation['source_installed'] is False and old_observation['actual_new_object_observed'] is False and
         old_observation['original_http_status'] is None,
         'Original transport exception and unknown HTTP status retained without inventing a failed compile')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 1040, 'All original1040 expectations')
    original_ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    fresh_runtime = D / 'hosted_official_runtime'
    need(str(original_ready) not in original_map and fresh_runtime != original_ready.parent and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'Fresh official runtime is disjoint from every original1040 input and the original READY')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 1041,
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
    for path, value in depth['protected_inputs'].items():
        keep(ROOT / path, value)
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    preserved = load(INTAKE / 'compiled_result_manifest.json')
    need(preserved['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         preserved['source_commit'] == '714b5048370f5c398219e8b9694756343d82e19f' and
         preserved['run_id'] == 51808834293 and preserved['job_id'] == 160168863006 and
         preserved['raw_json_reserialized'] is False and preserved['original_body_count'] == 20 and
         preserved['source_compile_calls_in_original_run'] == 1 and preserved['official_replays'] == 0 and
         preserved['full_kernel_acceptance'] is False and len(preserved['files']) == 51,
         'All52 original custody files retained without claiming an archive download')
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
    need(original_ready.stat().st_size == 3923 and
         sha(INTAKE / 'original_stdout/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original compile READY retained at its canonical path')
    scope_manifest = load(G / 'history/accepted_scope_preparation/manifest.json')
    need(len(scope_manifest['files']) == 25, 'Every prior scope/template payload retained')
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
    need(len(phase_manifest['files']) == 46 and phase_manifest['source_sha256'] == SOURCE and
         phase_manifest['accepted_dependencies'] == 80 and phase_manifest['target_closure'] == 81,
         'Exact original47-file compile-preparation scope')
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
                 G / 'wrapper_derivation.json', G / 'history/accepted_depth_wrapper.py.template', Path(__file__),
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
    row = {'name': 'ProfileReachLoopCut', 'module': MOD, 'namespace': NS,
           'endpoints': list(spec['endpoints']),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-reach-loop-cut-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 1,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileReachLoopCut': closure},
            'accepted_import_module_count': 80, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
            'compiled_only_result_commit': 'efbea1fff78df79778657881dd43ae1d9057a5ca',
            'compiled_only_acceptance_commit': 'f62931db4a90dd80da47bf00ee3f9a2dbe3ecd03',
            'compiled_only_source_commit': '714b5048370f5c398219e8b9694756343d82e19f',
            'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51808834293,
            'original_compile_job': 160168863006, 'original_compile_artifact': 17858035732,
            'original_compile_archive_sha256': '8b4c322fec155a66a16e7b70377607b4a18900987d27016c201f1d42fff04816',
            'original_compile_archive_downloaded': False, 'original_evidence_custody': 'SELECTED_ORIGINAL_STDOUT_BYTES',
            'original_compile_readback_sha256': COMPILED_READBACK,
            'original_compile_evidence_manifest_sha256': EVIDENCE_MANIFEST,
            'original_stdout_sha256': ORIGINAL_STDOUT, 'original_stdout_decode_sha256': DECODE_RECEIPT,
            'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'scope_template_review_sha256': SCOPE_REVIEW,
            'original_precompile_failure_sha256': OLD_FAILURE,
            'original_restoration_failure_sha256': OLD_RESTORATION_FAILURE,
            'original_failed_workflow_observation_sha256': OLD_OBSERVATION,
            'original_prior_workflow_run': 51802359926, 'original_prior_workflow_target_calls': 0,
            'observed_target_compilations': 1,
            'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
            'original_runtime_ready_path': str(original_ready.relative_to(ROOT)),
            'fresh_official_runtime_destination': str(fresh_runtime),
            'prior_rc_verification_sha256': RC_REPORT,
            'prior_depth_verification_sha256': DEPTH_REPORT,
            'new_profile_reach_loop_cut': True, 'chosen_witness_only': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-reach-loop-cut-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 1, 'accepted_imports': 80, 'closure_modules': 81,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
