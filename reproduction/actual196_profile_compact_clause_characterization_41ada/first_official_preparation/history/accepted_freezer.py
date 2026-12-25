#!/usr/bin/env python3
"""Freeze actual ProfileRankExactness compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_rank_exactness/first_compile'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankExactness'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankExactness'
SOURCE = 'b3917a97974300643a88f77ea9aa584e4aaf8ed115c5a47ab4b6d9d973181dcd'
OBJECT = 'f78868d18be528e286fb688f6cd36fe081d34478d47882ca6a7d9ea58535e8e6'
OBJECT_BYTES = 124656
COMP = 'df1b83c549be83b80d57301b50d9638fcd983071d12ec6bddc37d5b7552b9439'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = 'a0b56e9adb836112b7997216bca38668fd83b17cc0a0382e175f9836c145c247'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '232ec449aa7a5e76c413365320e0de1aadaba786ba207c1215225f90cf9e73f6'
INV = '53c0f321956da8a240e205d4b6bf26bb5b87affccc87d1db2f8b8ea1ed634122'
HARNESS = 'a06e0d314015d1df3b172016f4895aeed500b8aafc4dafc49fc2d28b09c43589'
TEMPLATE = '3546e45c5cc51dde7c173d584b0dbb0d8ad024e658aa8cd286ce1d701ed946cc'
SCOPE = 'a37cd3284e2c8d8425d9eb4a32d348813640d63186323f2b85c3a92c2a7b16a3'
COMMIT = '8a490135fbdc3807ba3431e6abddfbc93e701ec0'
SUBDIR = 'reproduction/actual196_profile_rank_exactness_41ada/hosted_first_compile'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '232ec449aa7a5e76c413365320e0de1aadaba786ba207c1215225f90cf9e73f6'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = 'a492e463e4cb62a82aee8958b38bcd1e0c19b70fd211dc8a8d36e6f559187844'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '9eae18308d920f51e583f4bae8393c05e7aba3593afbb458b8ed34ad6fe2ae03'
EVIDENCE_MANIFEST = 'cda52ecc06e89fd31d9f33652feac1360a111251ddd72e0a5f656f6e92e5e426'
COMPILED_READBACK = '3b01ba8c1a296ef6a3241e26f1f8d812bea17ba33c78065825d42ffba4e7bf34'
DECODE_RECEIPT = '5c96d223eb0737207740d75c897e239721e0af94d2b87232140e7d0a32bf8f02'
ORIGINAL_STDOUT = '22c45cc96fa598ec5f85b13fbe8f9ce3e3871cab49ad8c2cce8583430dfb0a37'
COMPILED_REVIEW = '2c78d4dedcf8df4c5f39a230d5f0419ef4273e7350996f8eefa3011ad0bbf78f'
SCOPE_REVIEW = '7373c107853671a348e4414da559dba874c2e5dd0cb03e374f1c91a2973473e3'
PARENT_TEMPLATE = 'c0e8be05705bfab5c8e1c0d04703af19fe43a5b8ca4b0280bbb897781b689848'
ORIGINAL_RUNTIME_READY = 'fecd5a336b19b8cec46fc7c6779184c9cd54edce06f0c8ea17ca8961ca984b88'
SCOPE_MANIFEST = '5195122e9bf3c69144e5e31853b35aff4976997e9959a42d13f4f0372b2c2345'
INPUTS = 'b8f5d3d1e3b012af2e853ca89d7004c7f7ad163c6198e35fb9c788fbff4f7fe8'
PHASE_MANIFEST = 'f6e42c2278186b849b6a55989e63f0603745e7497eb743a8af166e4c3f6f115f'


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
                      (D / 'compile_preparation/harness/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'custody_manifest.json', EVIDENCE_MANIFEST),
                      (INTAKE / 'metadata/original_byte_readback.json', COMPILED_READBACK),
                      (INTAKE / 'metadata/original_decode_invocation.json', DECODE_RECEIPT),
                      (INTAKE / 'provider/original_job.log', ORIGINAL_STDOUT),
                      (INTAKE / 'root_compiled_only_review.json', COMPILED_REVIEW),
                      (G / 'independent_scope_template_review.json', SCOPE_REVIEW),
                      (G / 'history/accepted_rank_wrapper.py.template', PARENT_TEMPLATE),
                      (G / 'history/accepted_scope_preparation/source_manifest.json', SCOPE_MANIFEST),
                      (D / 'harness/execution_inputs.json', INPUTS),
                      (D / 'original_hosted_compile_source/source_manifest.json', PHASE_MANIFEST),
                      (D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'original_stdout/native_runtime_ready.json', ORIGINAL_RUNTIME_READY),
                      (INTAKE / 'publication_readback.json', '1ef6d3adc15d12ff5bee8688dfed94e376e5ff691d0fffab50ea93cf951d5c07'),
                      (INTAKE / 'history/publication_object_endpoint_response.json', 'd9da05a3cb675cd65516156f550db743f8e680221b1be86b6496f80dbaf189b0')]:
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
    need(len(allowed) == 79, 'Exact common accepted79 before Rank and Depth')
    common = dict(allowed)
    dependency_groups = [
        ('rank', '5f3999536c5b4a7b82d9c69c8098b479a3d3b55cf451ccebde927cc2cd19afcb',
         '493076b1e431dbb143f6fd0508ff83a4e9dd2b10827c882d14045e44f915dfc4',
         'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness', 3),
        ('depth', 'df0d4cd3df0df952bf8005004ec6c8793e8e9788ac6937ed1d84ca893319d4cb',
         '6868fe41f29054369d537bf7f082864923da9bf8e368fecbd92e74f322ca4480',
         'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth', 8)]
    new_dependency_reports = []
    for group, primary_sha, review_sha, dependency_module, endpoint_count in dependency_groups:
        primary_path = D / 'actual_dependency_evidence' / group / 'primary.json'
        review_path = D / 'actual_dependency_evidence' / group / 'independent_review.json'
        need(sha(primary_path) == primary_sha and sha(review_path) == review_sha,
             'Exact independently accepted Rank/Depth original evidence')
        report = json.loads(primary_path.read_bytes())
        need(report['status'] == 'PASS' and report['module_count'] == report['fresh_kernel_replays'] == 1
             and report['fresh_endpoint_audits'] == endpoint_count and report['incomplete_modules'] == 0
             and report['compiler_sha256'] == COMPILER
             and report['checker_sha256'] == CHECKER
             and report['accepted_module_pins'] == common and len(report['modules']) == 1,
             'Separate actual Rank/Depth acceptance preserves the exact common79')
        new_dependency_reports.append(report)
        record = report['modules'][0]
        need(record['module'] == dependency_module and dependency_module not in allowed,
             'Distinct accepted Rank/Depth dependency')
        allowed[dependency_module] = {'source':record['source_sha256'],'object':record['object_sha256']}
    need(len(allowed) == 81, 'Exact accepted81 source/object union')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 82 and inventory['accepted_dependency_modules'] == 81
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['module_count'] == 1 and spec['endpoint_count'] == 3
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 3
         and all(isinstance(e, str) and e and '.' not in e for e in spec['endpoints']), 'Exact compiled RankExactness source endpoints')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 3987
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
    need(len(inventory['modules']) == 81 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 82 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_rank_wrapper.py.template').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['output_sha256'] == TEMPLATE
         and derivation['exact_inverse'] is True and len(derivation['edits']) == 10,
         'Exact reviewed Rank-to-RankExactness template derivation')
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
    need(inverse == old, 'Controller must exactly invert to the accepted Rank template')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'metadata/original_byte_readback.json')
    original_decode = load(INTAKE / 'metadata/original_decode_invocation.json')
    compiled_review = load(INTAKE / 'root_compiled_only_review.json')
    scope_review = load(G / 'independent_scope_template_review.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == '015764b6d46276b62f8e0a73ba6fcfdbed309b61' and
         original_report['run_id'] == 51799895049 and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and original_report['source_sha256'] == SOURCE and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and original_report['accepted_dependencies'] == 81 and
         original_report['compile_helper_invocations'] == original_report['new_target_compilations'] == 1 and
         original_report['old_import_compiles'] == original_report['old_proof_replays'] ==
         original_report['official_replays'] == original_report['fresh_imported_axiom_audits'] == 0 and
         original_report['full_kernel_acceptance'] is False and
         original_report['original_source_boundary'] == 'SOURCE_ONLY_UNBOUND_HISTORY_PRESERVED',
         'Original first compiled-only report, without official acceptance')
    need(original_readback['status'] == 'PASS_ORIGINAL_STRICT_COMPILE_BYTE_READBACK_OFFICIAL_PENDING' and
         original_readback['original_run_id'] == 51799895049 and original_readback['original_job_id'] == 160140455620 and
         original_readback['original_source_commit'] == original_report['source_commit'] and
         original_readback['source_sha256'] == SOURCE and original_readback['compile_receipt_sha256'] == COMP and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['compiled_only_report_sha256'] == COMPILED_REPORT and
         original_readback['compiler_log_sha256'] == sha(log) and
         original_readback['original_inputs'] == 1180 and original_readback['original_protection_entries'] == 1181 and
         original_readback['accepted_dependencies'] == 81 and original_readback['target_closure'] == 82 and
         original_readback['artifact_downloads'] == original_readback['archive_scans'] ==
         original_readback['compiler_calls_here'] == original_readback['checker_calls_here'] ==
         original_readback['official_replays'] == original_readback['fresh_imported_axiom_audits'] == 0 and
         original_readback['full_kernel_acceptance'] is False,
         'Original selected-stdout evidence readback without an archive or proof repetition')
    need(original_decode['status'] == 'PASS_EXACT_ORIGINAL_DIAGNOSTIC_CUSTODY' and
         original_decode['original_run_id'] == 51799895049 and original_decode['original_job_id'] == 160140455620 and
         original_decode['original_source_commit'] == original_report['source_commit'] and
         original_decode['decoder_invocations'] == original_decode['original_log_fetches'] == 1 and
         original_decode['artifact_downloads'] == original_decode['archive_scans'] == original_decode['proof_calls'] == 0 and
         original_decode['files_exported'] == 20 and original_decode['planned_roles'] == 23 and
         original_decode['frames'] == 826 and len(original_decode['records']) == 23 and
         original_decode['original_log_sha256'] == ORIGINAL_STDOUT,
         'Exact once-only original stdout custody')
    need(compiled_review['status'] == 'ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING' and
         compiled_review['reviewed_commit'] == '8f0676298da7bd7553f97c5e3b63ee5f53df6d81' and
         compiled_review['publication_readback_commit'] == '3877bba4a5da9f8470ecae2974a9d71e01b861e1' and
         compiled_review['source']['sha256'] == SOURCE and compiled_review['source']['bytes'] == 3987 and
         compiled_review['object']['sha256'] == OBJECT and compiled_review['object']['bytes'] == OBJECT_BYTES and
         compiled_review['compile_receipt']['sha256'] == COMP and
         compiled_review['original_compile']['source_commit'] == original_report['source_commit'] and
         compiled_review['original_compile']['run_id'] == 51799895049 and
         compiled_review['original_compile']['job_id'] == 160140455620 and
         compiled_review['original_compile']['attempt'] == 1 and
         compiled_review['current_before_after_1181_exact'] is True and
         compiled_review['original_1180_protection_keys_and_values_retained'] is True and
         compiled_review['accepted_dependencies'] == 81 and compiled_review['complete_closure'] == 82 and
         compiled_review['official_replays'] == compiled_review['fresh_imported_endpoint_audits'] == 0 and
         compiled_review['full_kernel_acceptance'] is False,
         'Independent original compiled-only acceptance')
    need(scope_review['status'] == 'PASS_PROFILE_RANK_EXACTNESS_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE' and
         scope_review['scope_sha256'] == SCOPE and scope_review['template_sha256'] == TEMPLATE and
         scope_review['helper_sha256'] == HELPER and scope_review['source_sha256'] == SOURCE and
         scope_review['module_count'] == 1 and scope_review['endpoint_count'] == 3 and
         scope_review['actual_plan_bound'] is False and scope_review['proof_calls'] == 0,
         'Independent inert scope/template review')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 1180, 'All original1180 expectations')
    original_ready = D / 'hosted_runtime/NATIVE_RUNTIME_READY.json'
    fresh_runtime = D / 'hosted_official_runtime'
    need(str(original_ready) not in original_map and fresh_runtime != original_ready.parent and
         not any(Path(p) == fresh_runtime or fresh_runtime in Path(p).parents for p in original_map),
         'Fresh official runtime is disjoint from every original1180 input and the original READY')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 1181,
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
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    preserved = load(INTAKE / 'custody_manifest.json')
    need(preserved['status'] == 'ORIGINAL_STRICT_COMPILE_SUCCESS_PENDING_ROOT_ACCEPTANCE_AND_OFFICIAL_GATE' and
         preserved['source_commit'] == '015764b6d46276b62f8e0a73ba6fcfdbed309b61' and
         preserved['run_id'] == 51799895049 and preserved['job_id'] == 160140455620 and preserved['attempt'] == 1 and
         preserved['artifact_downloads'] == preserved['archive_scans'] == 0 and
         preserved['original_body_count'] == 20 and preserved['original_role_count'] == 23 and
         len(preserved['files']) == preserved['file_count'] == 52,
         'All53 original custody files, without claiming an archive download')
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
    keep(INTAKE / 'custody_manifest.json', EVIDENCE_MANIFEST)
    keep(INTAKE / 'root_compiled_only_review.json', COMPILED_REVIEW)
    keep(original_ready, ORIGINAL_RUNTIME_READY)
    need(original_ready.stat().st_size == 3923 and
         sha(INTAKE / 'original_stdout/native_runtime_ready.json') == ORIGINAL_RUNTIME_READY,
         'Original first-compile READY retained at its canonical path')
    keep(INTAKE / 'publication_readback.json', '1ef6d3adc15d12ff5bee8688dfed94e376e5ff691d0fffab50ea93cf951d5c07')
    keep(INTAKE / 'history/publication_object_endpoint_response.json', 'd9da05a3cb675cd65516156f550db743f8e680221b1be86b6496f80dbaf189b0')
    for manifest_root, manifest_name, manifest_sha, count in [
            (G / 'history/accepted_scope_preparation', 'source_manifest.json', SCOPE_MANIFEST, 17),
            (D / 'original_hosted_compile_source', 'source_manifest.json', PHASE_MANIFEST, 119)]:
        original_manifest = load(manifest_root / manifest_name)
        need(len(original_manifest['files']) == count, 'Complete original source-preparation inventory')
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
                 G / 'wrapper_derivation.json', G / 'history/accepted_rank_wrapper.py.template', Path(__file__),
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
    row = {'name': 'ProfileRankExactness', 'module': MOD, 'namespace': NS,
           'endpoints': list(spec['endpoints']),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-rank-exactness-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 3,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileRankExactness': closure},
            'accepted_import_module_count': 81, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
            'compiled_only_result_commit': '8f0676298da7bd7553f97c5e3b63ee5f53df6d81',
            'compiled_only_acceptance_commit': '1189f4d97e06ebea5702cd6842f0195586ed51a8',
            'compiled_only_source_commit': '015764b6d46276b62f8e0a73ba6fcfdbed309b61',
            'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51799895049,
            'original_compile_job': 160140455620, 'original_compile_artifact': 17854790732,
            'original_compile_archive_sha256': 'd44b8e19af85fcfd0a6938a4fd851b0a533e63edbdd880f309adeb81b731f22c',
            'original_compile_archive_downloaded': False, 'original_evidence_custody': 'SELECTED_ORIGINAL_STDOUT_BYTES',
            'original_compile_readback_sha256': COMPILED_READBACK,
            'original_compile_evidence_manifest_sha256': EVIDENCE_MANIFEST,
            'original_stdout_sha256': ORIGINAL_STDOUT, 'original_stdout_decode_sha256': DECODE_RECEIPT,
            'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'scope_template_review_sha256': SCOPE_REVIEW,
            'global_target_compile_ordinal': 1, 'original_compile_attempt': 1,
            'original_runtime_ready_sha256': ORIGINAL_RUNTIME_READY,
            'original_runtime_ready_path': str(original_ready.relative_to(ROOT)),
            'fresh_official_runtime_destination': str(fresh_runtime),
            'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_rank_exactness': True, 'chosen_witness_only': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-rank-exactness-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 3, 'accepted_imports': 81, 'closure_modules': 82,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
