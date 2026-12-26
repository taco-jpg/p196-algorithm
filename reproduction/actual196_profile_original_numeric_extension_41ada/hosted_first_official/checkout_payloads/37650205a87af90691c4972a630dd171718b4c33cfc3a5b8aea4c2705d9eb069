#!/usr/bin/env python3
"""Freeze actual ProfileStrengthenedWitness compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_strengthened_witness/first_compile'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness'
SOURCE = '470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca'
OBJECT = 'de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e'
OBJECT_BYTES = 203512
COMP = 'd44ff77e94628a1f81ee22352cbe04dbbd2f7aaedbc87dc7c29891af0336cc7b'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = '679064a806add72c12936dabfd39112cb653980c4265172fe0d633862309be2c'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '9dcaee02dc2a2c1425ccc7886e08c70ce99aaff874c14d4d8d2680eedb1041ce'
INV = '9af8242c27af85a5d68694b3c17b775adbe4813e0119708f4ab326720458a9df'
HARNESS = '92b6b9ccd36ee67dbd3097dd9b8f335197dec58d41a1755b016719fc63c793e8'
TEMPLATE = '62e7ab9227af1f44df930c157ad8081f1d2c498bc7f9fe76e9c0217041ef79a4'
SCOPE = 'ec8befa188e05ada3fccfe6431aae7c28037a29dc674fb2b2632be41b2691c5f'
COMMIT = 'fd243e1b7a6a0b81cf0eb5bc8e40d578a5bbbb13'
SUBDIR = 'reproduction/actual196_profile_strengthened_witness_41ada/hosted_first_compile'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '917abeb33052eeff80ede5f6bcea2629be758a4b5a6eae0b1f4fb18fd8f7f936'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = '9c867b9fd10e96912f874546d79fccccddcf494e542976e82a38cbd0430091cf'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = '6a122a48163ca76a5ab0c94f3efa6a7ce67fbdf4dc7650421f9a5b1c13def5ad'
MEMBER_INVENTORY = '5a16faad60042e8bce10b8359c216df4aedeb647a399e2f9b61273e2dc54bb12'
INTAKE_READBACK = 'b14dbde1bbaa7ae3491807cfbae5a02cae8bd5a1b8162237e6c1dbbbd50e259b'
INTAKE_RECEIPT = 'b6d970e90385a888cc67e87abd4d4a7173586914ae4d6fa598c9be6dd8a7c743'
ARCHIVE = '9fbaddfb5cdeb37f89196208d1fa3fa3959e0f941b0789668f3a80337ffb808d'
INTAKE_REVIEW = '5d850e93f7dfe4598a6ebb2d3c441026ce6bceec916537adddb0971f41ab3eab'
COMPILED_RESULT_COMMIT = '1ad98d16a40f09a0ad7d3db87d62e3e23e7c5ea6'
ORIGINAL_RUN = 51761624175
ORIGINAL_ARTIFACT = 17838363336
ORIGINAL_MEMBER_COUNT = 211
PARENT_ROUTE_WRAPPER = 'f0fe4c413ffef8a0e6974a3471886f596234562d092476f09993f4c7fd242277'
SCOPE_TEMPLATE_REVIEW = '6ea7f584fa53578e35d80bf86c377e8f403443489e62a890744a7a276b0c88f5'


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
    need(all(type(value) is str and len(value) == 64 and all(c in '0123456789abcdef' for c in value)
             for value in (OBJECT, COMP, COMPILED_REPORT, MEMBER_INVENTORY, INTAKE_READBACK,
                           INTAKE_RECEIPT, ARCHIVE, INTAKE_REVIEW)) and
         type(OBJECT_BYTES) is int and 64 <= OBJECT_BYTES <= 4 * 1024**2 and
         all(type(value) is str and len(value) == 40 and all(c in '0123456789abcdef' for c in value)
             for value in (COMMIT, COMPILED_RESULT_COMMIT)) and
         all(type(value) is int and value > 0 for value in (ORIGINAL_RUN, ORIGINAL_ARTIFACT)) and
         type(ORIGINAL_MEMBER_COUNT) is int and 0 < ORIGINAL_MEMBER_COUNT <= 512,
         'Genuine original compile, intake and object identities must be bound before metadata freezing')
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
                      (G / 'history/original_source_endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'original_member_inventory.json', MEMBER_INVENTORY),
                      (INTAKE / 'compiled_only_readback.json', INTAKE_READBACK),
                      (INTAKE / 'original_compile_intake_receipt.json', INTAKE_RECEIPT),
                      (INTAKE / 'original_artifact.zip', ARCHIVE),
                      (INTAKE / 'independent_actual_readback_review.json', INTAKE_REVIEW),
                      (G / 'history/accepted_route_wrapper.py.txt', PARENT_ROUTE_WRAPPER),
                      (G / 'scope_template_source_review.json', SCOPE_TEMPLATE_REVIEW)]:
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
    joint_dependency_reports = {}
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
        report_path = D / 'actual_dependency_evidence' / key / 'primary.json'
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
        joint_dependency_reports[key] = report
        allowed[module_name] = {'source': expected_source, 'object': expected_object}
    need(len(allowed) == 82,
         'Exact accepted82 source/object identities')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 83 and inventory['accepted_dependency_modules'] == 82
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS
         and spec['module_count'] == 1 and spec['endpoint_count'] == 1
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 1
         and all(isinstance(e, str) and e and '.' not in e for e in spec['endpoints']), 'Exact compiled Joint source endpoint')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and source.stat().st_size == 4829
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
    need(len(inventory['modules']) == 82 and {r['module'] for r in inventory['modules']} == set(allowed),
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
    need(len(closure) == 83 and reached == set(closure) == set(allowed) | {MOD}, 'Complete target closure')
    old = (G / 'history/accepted_route_wrapper.py.txt').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent']['sha256'] == PARENT_ROUTE_WRAPPER and
         derivation['result']['sha256'] == TEMPLATE and derivation['forward_inverse_exact'] is True,
         'Exact reviewed Joint-to-Route controller derivation pins')
    inverse = template
    for edit in reversed(derivation['edits']):
        need(type(edit['count']) is int and edit['count'] == len(edit['positions']),
             'Exact sequential replacement count')
        for index in range(len(edit['positions']) - 1, -1, -1):
            position = edit['positions'][index] + index * (len(edit['new']) - len(edit['old']))
            need(inverse[position:position + len(edit['new'])] == edit['new'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['old'] + inverse[position + len(edit['new']):]
    need(inverse == old, 'Controller must exactly invert to accepted RouteProjection source')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'compiled_only_readback.json')
    original_intake = load(INTAKE / 'original_compile_intake_receipt.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == COMMIT and
         original_report['run_id'] == ORIGINAL_RUN and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and
         original_report['full_kernel_acceptance'] is False, 'Original actual compiled-only report')
    need(original_readback['status'] == 'PASS_ORIGINAL_COMPILED_ONLY_ARTIFACT_NO_OFFICIAL_VERIFICATION' and
         original_readback['compile_receipt_sha256'] == COMP and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['complete_closure'] == closure and
         original_intake['status'] == original_readback['status'] and
         original_intake['original_artifact'] == ORIGINAL_ARTIFACT and
         original_intake['artifact_sha256'] == ARCHIVE and
         original_intake['compiler_calls'] == original_intake['checker_calls'] == original_intake['proof_replays'] == 0,
         'Completed independent original artifact intake with no official verification')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 1253, 'All original1253 expectations')
    need(str(source) not in original_map, 'Target source is additional to the original protected inputs')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 1254,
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
    for key, report in joint_dependency_reports.items():
        keep(D / 'actual_dependency_evidence' / key / 'primary.json')
        for path, value in report['protected_inputs'].items():
            keep(ROOT / path, value)
    for path, value in joint_dependency_reports['cutoff']['original_interruption_inputs'].items():
        keep(ROOT / path, value)
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    members = load(INTAKE / 'original_member_inventory.json')
    need(members['original_artifact'] == ORIGINAL_ARTIFACT and members['original_archive_sha256'] == ARCHIVE and
         members['member_count'] == len(members['files']) == ORIGINAL_MEMBER_COUNT, 'Every observed original member retained')
    seen = set()
    for entry in members['files']:
        relative = Path(entry['path'])
        need(not relative.is_absolute() and '..' not in relative.parts and relative.as_posix() == entry['path'] and
             entry['path'] not in seen, 'Canonical unique original archive member')
        seen.add(entry['path'])
        member = INTAKE / 'original_members' / relative
        need(member.stat().st_size == entry['bytes'], 'Original member size')
        keep(member, entry['sha256'])
    for name in ('original_member_inventory.json', 'compiled_only_readback.json',
                 'original_compile_intake_receipt.json', 'original_artifact.zip', 'independent_actual_readback_review.json'):
        keep(INTAKE / name)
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
                 D / 'harness/import_inventory.json', D / 'harness/compile_new_module.py', D / 'prepared_source/first_compile_boundary.unbound.json',
                 G / 'source_scope.py.inc', G / 'run_first_replay.py.template', G / 'replay_owned_module.py',
                 G / 'wrapper_derivation.json', G / 'history/accepted_route_wrapper.py.txt', Path(__file__),
                 RC / 'verification.json', RC / 'official_gate/independent_replay_review.json',
                 RC / 'official_gate/run_first_replay.py', G / 'history/original_source_endpoint_plan.json',
                 D / 'hosted_first_compile/compiled_only_report.json',
                 G / 'freezer_derivation.json', G / 'scope_derivation.json',
                 G / 'source_preparation.json', G / 'manifest.json', G / 'scope_template_source_review.json',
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
    row = {'name': 'ProfileStrengthenedWitness', 'module': MOD, 'namespace': NS,
           'endpoints': list(spec['endpoints']),
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-strengthened-witness-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 1,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileStrengthenedWitness': closure},
            'accepted_import_module_count': 82, 'accepted_imports_compiled': 0, 'accepted_imports_replayed': 0,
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
             'compiled_only_source_commit': COMMIT,
             'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': ORIGINAL_RUN,
             'original_compile_artifact': ORIGINAL_ARTIFACT, 'original_compile_archive_sha256': ARCHIVE,
             'original_compile_readback_sha256': INTAKE_READBACK, 'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_strengthened_witness': True, 'chosen_witness_only': True,
            'prior_output_support_verification_sha256': 'c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9',
            'prior_route_projection_verification_sha256': 'd191955b87078de8d2d337fb11535477dad7863a43e329ed26dfd5f6aaee61ba',
            'prior_cutoff_verification_sha256': 'e83d49aa4d81b2098158679ea6f1fccd9c2f45935f285f3f0be546a409dadb55',
            'original_cutoff_unknown_attempt_preserved': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    rendered = template
    for token, value in {'__ACTUAL_SOURCE_PLAN_SHA__': SPLAN, '__ACTUAL_COMPILED_SOURCE_COMMIT__': COMMIT,
                         '__ACTUAL_INVENTORY_SHA__': INV, '__ACTUAL_COMPILE_HARNESS_SHA__': HARNESS}.items():
        need(rendered.count(token) == 1, 'Each actual evidence token is unique')
        rendered = rendered.replace(token, value)
    write(G / 'plan.json', dumped(plan))
    wrapper = rendered.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    need('__ACTUAL_' not in wrapper, 'No unbound token in the populated official wrapper')
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-strengthened-witness-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 1, 'accepted_imports': 82, 'closure_modules': 83,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
