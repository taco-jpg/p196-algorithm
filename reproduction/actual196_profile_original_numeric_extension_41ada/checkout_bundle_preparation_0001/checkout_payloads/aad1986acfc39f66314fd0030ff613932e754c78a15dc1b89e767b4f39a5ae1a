#!/usr/bin/env python3
"""Freeze actual ProfileOutputSupport compile evidence for its first official replay.

Only source files, existing objects and retained JSON/logs are read. This
program never imports the replay helper or starts Lean, a checker or a solver.
"""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_output_support'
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
MOD = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport'
NS = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport'
SOURCE = '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9'
OBJECT = 'fe3bddeb0188fadc0096c4681013696531f9a0e6ac7c59ba404a438db45c731b'
OBJECT_BYTES = 323648
COMP = '8fdefb3328c427b6543b1ed86abc37ef35efbc78b5fdbb10560c0834e740289c'
OLDWRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
OLD_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BRIDGE = 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713'
INACTIVE = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
RESTORATION = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
NATIVE_REPORT = '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'
EXTRA_RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
COMPILE_REVIEW = 'fb9a4350e39d69a85c273f75fe0e3218f0f47ec071196553dcdc57d7f1c2c7aa'
PRIMARY = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
ANCHOR = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
SPLAN = '72c3274700d2a5cc01440e2d32ced498bbc2063575e0a697a448a4b372ffb2cb'
INV = 'a1bda3d6a4be1526b3ddb96d7ddceaf513de5f7f212d7e2d235185b5a4b8b274'
HARNESS = '59261a5c95cefd1f417a7dcb68920774a7dec1cdab2531876b67df234545e913'
TEMPLATE = '2168dc0c8f727c7e8db578d8abe9d08b56d6b94a302bf5a215f5a35c3d7410f6'
SCOPE = '4ea1e7c956e5827cbfc8d9edf38348895cd1b4b84add67563431693fdb3398a1'
COMMIT = '02be708e2ed4100c90bc82d783350ec95fa63d8e'
SUBDIR = 'reproduction/actual196_profile_output_support_41ada/compile_preparation'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
PUBLISHED_PLAN = '72c3274700d2a5cc01440e2d32ced498bbc2063575e0a697a448a4b372ffb2cb'
REVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
SOURCE_REVIEW = 'c7d852899e3e1eae3e031cb2376378b479c2b3784e6d513514113e5402da0a35'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
RC_REPORT = '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e'
COMPILED_REPORT = 'ed961b516b0d76810563883b5b152ec9e90586951e8624010ecb8e675dce9268'
MEMBER_INVENTORY = '56d7a729e8bc01485df4f7c68e61b7567b1d3a0ade039fef8e3eea742adcac55'
INTAKE_READBACK = 'acad0619b98dc1f0b1fa93bc83d08b08f8c1d2915757c786ec83d81b30b4cd5d'
INTAKE_RECEIPT = '686a4c37e4cff9cff64145f75b38b031532c7d67b6ec93aeb4bb3258fb5d091f'
ARCHIVE = 'c9f0632fec3c6c6c60a3ceedf3522f91adcc1c46d2ab9731d637f8dc46f1369c'
INTAKE_REVIEW = '3bff5e932415c49a49ce9a036d34cde402aa220f27817d0cdcca826f73941fea'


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
                      (D / 'compile_preparation/endpoint_plan.json', PUBLISHED_PLAN),
                      (REVERSE / 'verification.json', REVERSE_REPORT),
                      (D / 'source_api_review.json', SOURCE_REVIEW), (RC / 'verification.json', RC_REPORT),
                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),
                      (INTAKE / 'original_member_inventory.json', MEMBER_INVENTORY),
                      (INTAKE / 'compiled_only_readback.json', INTAKE_READBACK),
                      (INTAKE / 'original_compile_intake_receipt.json', INTAKE_RECEIPT),
                      (INTAKE / 'original_artifact.zip', ARCHIVE),
                      (INTAKE / 'independent_actual_readback_review.json', INTAKE_REVIEW)]:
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
    need(len(allowed) == 79, 'Exactly79 accepted imports before the new output-support theorem')
    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')
    need(inventory['prospective_total_module_closure'] == 80 and inventory['accepted_dependency_modules'] == 79
         and inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Logical inventory scope')
    need(spec['module'] == MOD and spec['source']['sha256'] == SOURCE and spec['source']['bytes'] == 14363
         and spec['module_count'] == 1 and spec['endpoint_count'] == 8
         and len(spec['endpoints']) == len(set(spec['endpoints'])) == 8
         and all(e.startswith(NS + '.') for e in spec['endpoints']), 'Exact repaired source endpoints')
    source = B.joinpath(*MOD.split('.')).with_suffix('.lean')
    obj = source.with_suffix('.olean')
    need(source.is_file() and not source.is_symlink() and obj.is_file() and not obj.is_symlink(),
         'Regular actual source and object required')
    need(sha(source) == SOURCE and sha(obj) == OBJECT and obj.stat().st_size == OBJECT_BYTES
         and obj.read_bytes()[:5] == b'olean', 'Actual repaired object')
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
    old = (RC / 'official_gate/run_first_replay.py').read_text()
    template = (G / 'run_first_replay.py.template').read_text()
    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['original_wrapper_sha256'] == OLDWRAPPER and derivation['template_sha256'] == TEMPLATE
         and derivation['helper_sha256'] == HELPER, 'Exact controller derivation pins')
    inverse = template
    for edit in reversed(derivation['edits']):
        position = edit['offset']
        need(inverse[position:position + len(edit['after'])] == edit['after'], 'Exact inverse offset')
        inverse = inverse[:position] + edit['before'] + inverse[position + len(edit['after']):]
    need(inverse == old, 'Controller must exactly invert to accepted RcLeastWitness source')
    ast.parse(template)
    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')
    original_readback = load(INTAKE / 'compiled_only_readback.json')
    original_intake = load(INTAKE / 'original_compile_intake_receipt.json')
    need(original_report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         original_report['source_commit'] == 'b98ff9ea9c08ea16a9c1ff1e2d9c0864918857d5' and
         original_report['run_id'] == 51741320898 and original_report['run_attempt'] == 1 and
         original_report['compile_receipt_sha256'] == COMP and
         original_report['object_sha256'] == OBJECT and original_report['object_bytes'] == OBJECT_BYTES and
         original_report['complete_closure'] == closure and
         original_report['full_kernel_acceptance'] is False, 'Original actual compiled-only report')
    need(original_readback['status'] == 'PASS_ORIGINAL_COMPILED_ONLY_ARTIFACT_NO_OFFICIAL_VERIFICATION' and
         original_readback['compile_receipt_sha256'] == COMP and
         original_readback['object_sha256'] == OBJECT and original_readback['object_bytes'] == OBJECT_BYTES and
         original_readback['complete_closure'] == closure and
         original_intake['status'] == original_readback['status'] and
         original_intake['original_artifact'] == 17830999344 and
         original_intake['artifact_sha256'] == ARCHIVE and
         original_intake['compiler_calls'] == original_intake['checker_calls'] == original_intake['proof_replays'] == 0,
         'Completed independent original artifact intake with no official verification')
    original_inputs = load(D / 'harness/execution_inputs.json')
    original_map = {r['path']: r['sha256'] for r in original_inputs['protected_files']}
    need(len(original_inputs['protected_files']) == len(original_map) == 820, 'All original820 expectations')
    original_map[str(source)] = SOURCE
    need(cr['protected_inputs_before'] == original_map and len(original_map) == 821,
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
    accepted_dir = REVERSE / 'accepted_result'
    accepted_manifest = load(accepted_dir / 'accepted_result_manifest.json')
    for row in accepted_manifest['files']:
        keep(accepted_dir / row['path'], row['sha256'])
    keep(accepted_dir / 'accepted_result_manifest.json')
    members = load(INTAKE / 'original_member_inventory.json')
    need(members['original_artifact'] == 17830999344 and members['original_archive_sha256'] == ARCHIVE and
         members['member_count'] == len(members['files']) == 82, 'All original82 members retained')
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
                 D / 'harness/import_inventory.json', D / 'harness/compile_new_module.py', D / 'compile_preparation/source_derivation.json',
                 G / 'source_scope.py.inc', G / 'run_first_replay.py.template', G / 'replay_owned_module.py',
                 G / 'wrapper_derivation.json', G / 'history/accepted_rc_wrapper.py.txt', Path(__file__),
                 RC / 'verification.json', RC / 'official_gate/independent_replay_review.json',
                 D / 'hosted_first_compile/compiled_only_report.json',
                 G / 'freezer_derivation.json', G / 'scope_derivation.json',
                 G / 'source_preparation.json', G / 'manifest.json',
                 cp, log, snapshot, cp.parent / 'module.olean']:
        keep(path)
    for directory in [D / 'compile_preparation_history', D / 'compile_history',
                      D / 'source_packet', D / 'harness/history', D / 'compile_preparation',
                      D / 'hosted_first_compile', G / 'history']:
        for path in sorted(directory.rglob('*')):
            if path.is_file():
                keep(path)
    files = dict(sorted(files.items()))
    allowed = dict(sorted(allowed.items()))
    closure = dict(sorted(closure.items()))
    row = {'name': 'ProfileOutputSupport', 'module': MOD, 'namespace': NS,
           'endpoints': [e.removeprefix(NS + '.') for e in spec['endpoints']],
           'source': str(source.relative_to(ROOT)), 'source_sha256': SOURCE,
           'object': str(obj.relative_to(ROOT)), 'object_sha256': OBJECT, 'object_bytes': OBJECT_BYTES,
           'compile_receipt': str(cp.relative_to(ROOT)), 'compile_receipt_sha256': COMP,
           'compile_log': str(log.relative_to(ROOT)), 'compile_log_sha256': sha(log),
           'source_snapshot': str(snapshot.relative_to(ROOT)), 'compile_harness_sha256': HARNESS}
    plan = {'schema': 'p196-profile-output-support-first-official-plan-v1',
            'status': 'PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY',
            'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
            'source_endpoint_plan_sha256': SPLAN, 'published_endpoint_plan_sha256': PUBLISHED_PLAN,
            'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 8,
            'modules': [row], 'files': files, 'accepted_module_pins': allowed, 'closures': {'ProfileOutputSupport': closure},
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
            'compiled_only_result_commit': 'ae89e60dce20eb367484501c8523f4e782b81960',
             'compiled_only_source_commit': 'b98ff9ea9c08ea16a9c1ff1e2d9c0864918857d5',
             'compiled_only_report_sha256': COMPILED_REPORT, 'original_compile_run': 51741320898,
             'original_compile_artifact': 17830999344, 'original_compile_archive_sha256': ARCHIVE,
             'original_compile_readback_sha256': INTAKE_READBACK, 'prior_rc_verification_sha256': RC_REPORT,
            'new_profile_output_support': True, 'chosen_witness_only': True,
            'concrete_dimacs_map_claimed': False, 'full_native_cnf_equivalence_claimed': False}
    need(template.count('__ACTUAL_PLAN_SHA__') == 1, 'Unique actual plan placeholder')
    write(G / 'plan.json', dumped(plan))
    wrapper = template.replace('__ACTUAL_PLAN_SHA__', sha(G / 'plan.json'))
    ast.parse(wrapper)
    write(G / 'run_first_replay.py', wrapper.encode())
    for path, pin in files.items():
        need(sha(ROOT / path) == pin['sha256'], 'Freeze changed protected input')
    receipt = {'schema': 'p196-profile-output-support-plan-freeze-v1', 'status': 'SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF',
               'source_packet_commit': COMMIT, 'source_packet_subdirectory': SUBDIR,
               'plan_sha256': sha(G / 'plan.json'), 'wrapper_sha256': sha(G / 'run_first_replay.py'),
               'template_sha256': TEMPLATE, 'freezer_sha256': sha(Path(__file__)), 'helper_sha256': HELPER,
               'source_sha256': SOURCE, 'object_sha256': OBJECT, 'compile_receipt_sha256': COMP,
               'modules': 1, 'endpoints': 8, 'accepted_imports': 79, 'closure_modules': 80,
               'protected_files': len(files), 'compiler_calls': 0, 'checker_calls': 0,
               'controls_executed': 0, 'old_proof_replays': 0}
    write(G / 'freeze_receipt.json', dumped(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
