from pathlib import Path
import ast
import hashlib
import json

ROOT = Path(__file__).resolve().parent.parent
REPO = ROOT / 'repository'
PREFIX = 'reproduction/actual196_profile_reach_loop_cut_41ada'
P = REPO / PREFIX / 'hosted_first_compile'
C = REPO / PREFIX / 'first_compile_preparation'
checks = []
def need(ok, name):
    if not ok:
        raise ValueError(name)
    checks.append({'name': name, 'pass': True})
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def read(path):
    need(path.is_file() and not path.is_symlink(), 'Regular local source ' + str(path.relative_to(ROOT)))
    return path.read_bytes()
def obj(path):
    return json.loads(read(path))
def check(path, pin, size=None, blob=None):
    raw = read(path)
    need(sha(raw) == pin and (size is None or len(raw) == size), 'Exact source bytes ' + str(path.relative_to(ROOT)))
    if blob:
        need(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == blob,
             'Exact original Git identity ' + str(path.relative_to(ROOT)))
    return raw

manifest = obj(P / 'source_manifest.json')
need(manifest['schema'] == 'p196-hosted-profile-reach-loop-cut-source-manifest-v1', 'Unchanged source manifest schema')
rows = manifest['files']
need(len(rows) == len({r['path'] for r in rows}), 'Unique manifest paths')
for row in rows:
    rel = Path(row['path'])
    need(not rel.is_absolute() and '..' not in rel.parts, 'Canonical manifest path ' + row['path'])
    check(P / rel, row['sha256'], row['bytes'])
actual = {str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}
need(actual == {r['path'] for r in rows} | {'source_manifest.json'}, 'Exact complete active package inventory')

preserved = obj(P / 'transport_repair/original_hosted_preservation.json')
need(preserved['original_file_count'] == len(preserved['files']) == 69, 'All original sixty-nine hosted files preserved')
for row in preserved['files']:
    check(P / row['preserved_path'], row['sha256'], row['bytes'], row['original_git_blob'])
changed = {r['original_path'] for r in preserved['files'] if r['original_path'] != r['preserved_path']}
need(changed == {'restore_inputs.py', 'plan.json', 'run_first_compile.py',
                 'review_request.json', 'source_manifest.json'}, 'Only five original active files changed')

plan = obj(P / 'plan.json')
parent = obj(P / 'history/original_hosted_pre_transport/plan.json')
for name in parent:
    if name != 'restorer_sha256':
        need(plan[name] == parent[name], 'Unchanged original plan field ' + name)
need(set(plan) - set(parent) == {'transport_repair'}, 'Only new transport metadata block')
parent_inventory = obj(P / 'history/parent_source_inventory.json')
need(len(parent_inventory['files']) == 47 and parent_inventory['commit'] == plan['compile_preparation_commit'],
     'Original forty-seven preparation inputs')
for row in parent_inventory['files']:
    check(C / row['path'], row['sha256'], row['bytes'])
need({str(p.relative_to(C)) for p in C.rglob('*') if p.is_file()} ==
     {r['path'] for r in parent_inventory['files']}, 'Complete exact preparation directory')
check(REPO / plan['workflow_path'], plan['workflow_sha256'])
need(read(REPO / plan['workflow_path']) == read(P / 'workflow.yml.draft'),
     'Original workflow byte-identical in both locations')
workflow = read(P / 'workflow.yml.draft').decode()
need('branches: [' + plan['branch'] + ']' in workflow, 'Original owned branch trigger retained')
need('/hosted_first_compile/*.log' in workflow, 'Original workflow retains the complete transport trace')
need(not (P / 'dispatch.json').exists() and not (P / 'independent_hosted_review.json').exists(),
     'No fabricated final execution review or dispatch')

derivation = obj(P / 'hosted_transport_derivation.json')
for kind, path in [('restorer', 'restore_inputs.py'), ('plan', 'plan.json'), ('coordinator', 'run_first_compile.py')]:
    d = derivation[kind]
    original = read(P / 'history/original_hosted_pre_transport' / path).decode()
    target = read(P / path).decode()
    need(sha(original.encode()) == d['parent_sha256'] and sha(target.encode()) == d['output_sha256'],
         'Exact derivative endpoints ' + kind)
    need(d['operation_count'] == len(d['edits']) and
         d['replacement_count'] == sum(len(e['offsets']) for e in d['edits']), 'Correct aggregate counters ' + kind)
    current = original
    for i, e in enumerate(d['edits']):
        need(sha(current.encode()) == e['before_sha256'], f'Forward input {kind}/{i}')
        offsets, start = [], 0
        while True:
            at = current.find(e['before'], start)
            if at < 0:
                break
            offsets.append(at)
            start = at + len(e['before'])
        need(offsets == e['offsets'], f'Exact original occurrences {kind}/{i}')
        for at in reversed(offsets):
            current = current[:at] + e['after'] + current[at + len(e['before']):]
        need(sha(current.encode()) == e['after_sha256'], f'Forward output {kind}/{i}')
    need(current == target, 'Complete forward transformation ' + kind)
    for i, e in reversed(list(enumerate(d['edits']))):
        for at in reversed(e['after_offsets']):
            need(current[at:at + len(e['after'])] == e['after'], f'Exact inverse occurrence {kind}/{i}')
            current = current[:at] + e['before'] + current[at + len(e['after']):]
    need(current == original, 'Complete inverse transformation ' + kind)
need([derivation[k]['operation_count'] for k in ['restorer', 'plan', 'coordinator']] == [7, 2, 1],
     'Exact seven/two/one operation boundary')
old_coordinator = read(P / 'history/original_hosted_pre_transport/run_first_compile.py').decode()
new_coordinator = read(P / 'run_first_compile.py').decode()
need(old_coordinator.replace(sha(read(P / 'history/original_hosted_pre_transport/plan.json')),
                             sha(read(P / 'plan.json'))) == new_coordinator,
     'Sole coordinator change is actual PLAN_SHA')
def blocks(text):
    tree = ast.parse(text)
    return {n.name: ast.get_source_segment(text, n) for n in tree.body
            if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
need(blocks(old_coordinator) == blocks(new_coordinator), 'Every coordinator function and class unchanged')

counter = obj(P / 'transport_repair/source_derivation.json')
old_counter = obj(P / 'transport_repair/history/aggregate_count_draft/source_derivation.json')
need(counter['operation_count'] == 7 and counter['replacement_count'] == 8, 'Published counters repaired to seven/eight')
old_counter['operation_count'], old_counter['replacement_count'] = 7, 8
need(old_counter == counter, 'Only two aggregate metadata values repaired')

requirements = obj(P / 'requirements.json')
inputs = obj(P / 'compile_source/harness/execution_inputs.json')
inventory = obj(P / 'compile_source/harness/import_inventory.json')
need(len(requirements['destinations']) == len(inputs['protected_files']) == 1040 and
     len(requirements['contents']) == 695, 'Unchanged 1040 paths and 695 payloads')
need({r['path']: r['sha256'] for r in requirements['destinations']} ==
     {r['path']: r['sha256'] for r in inputs['protected_files']}, 'Exact complete protected/restored map')
need(len(inventory['modules']) == inventory['accepted_dependency_modules'] == 80 and
     inventory['prospective_total_module_closure'] == 81, 'Unchanged eighty-import closure')
for name, key in [('requirements.json', 'requirements_sha256'),
                  ('restore_inputs.py', 'restorer_sha256'),
                  ('compile_source/harness/compile_new_module.py', 'harness_sha256'),
                  ('compile_source/harness/execution_inputs.json', 'execution_inputs_sha256'),
                  ('compile_source/harness/import_inventory.json', 'inventory_sha256'),
                  ('compile_source/ProfileReachLoopCut.lean.txt', 'source_sha256')]:
    check(P / name, plan[key])
need(plan['compiler_command'] == parent['compiler_command'] and plan['first_timeout_seconds'] == 60 and
     plan['address_space_limit_bytes'] == 8589934592 and plan['lean_threads'] == 1 and
     plan['stack_kib'] == 262144, 'Unchanged single strict first compiler command and limits')

transport = plan['transport_repair']
need(transport['original_run_id'] == 51802359926 and transport['original_job_id'] == 160148281629 and
     transport['original_compiler_helper_invocations'] == transport['original_official_replays'] == 0,
     'Exact original zero-compiler continuation')
failure = obj(P / 'history/original_failure_51802359926/original_stdout/coordinator_failure.json')
restoration = obj(P / 'history/original_failure_51802359926/original_stdout/restoration_failure.json')
need(failure['phase'] == 'EXACT_INPUT_RESTORATION' and failure['compile_helper_invocations'] == 0 and
     failure['official_replays'] == 0 and restoration['error_class'] == 'RemoteDisconnected' and
     restoration['p196_compilations'] == restoration['p196_replays'] == 0,
     'Actual original failure remains transport-only before compiler')
check(P / 'history/original_failure_51802359926/original_stdout/restoration_driver_log.log',
      transport['original_restoration_driver_sha256'], blob=transport['original_restoration_driver_git_blob'])
check(P / 'transport_repair/reference/root_original_failure_review.json',
      transport['independent_original_failure_review_sha256'])
check(P / 'transport_repair/reference/root_transport_source_review.json',
      'd87c32377710e23298a370b0ff7de718ce8fd2c04a88aa4bda514e5495c4c9a2')
source_check = obj(P / 'transport_repair/source_checks.json')
need(source_check['restorer_sha256'] == plan['restorer_sha256'] and source_check['check_count'] == 86 and
     source_check['network_calls'] == source_check['proof_calls'] == 0,
     'Actual source-only successor checks retained')
request = obj(P / 'review_request.json')
for key in ['plan_sha256', 'coordinator_sha256', 'restorer_sha256', 'workflow_sha256',
            'requirements_sha256', 'harness_sha256', 'execution_inputs_sha256',
            'dependency_guard_sha256', 'dependency_binding_sha256', 'compile_contract_sha256',
            'acceptance_contracts_sha256']:
    expected = sha(read(P / 'plan.json')) if key == 'plan_sha256' else (
        sha(read(P / 'run_first_compile.py')) if key == 'coordinator_sha256' else plan[key])
    need(request[key] == expected, 'Exact independent review input ' + key)
publication = obj(P / 'transport_repair/source_publication_contract.json')
need(publication['source_branch'] != publication['activation_branch'] == plan['branch'] and
     publication['expected_previous_activation_head'] == '5ddab9c9464f83e1612adf068836af41720f0976' and
     publication['root_only_activation'] is True, 'Distinct inert source and controlled original-branch activation')
receipt = {'schema': 'p196-loop-cut-corrected-hosted-packet-local-readback-v1',
           'status': 'PASS_LOCAL_SOURCE_BOUND_TRANSPORT_PACKET_ONLY',
           'plan_sha256': sha(read(P / 'plan.json')), 'coordinator_sha256': sha(read(P / 'run_first_compile.py')),
           'restorer_sha256': plan['restorer_sha256'], 'source_manifest_sha256': sha(read(P / 'source_manifest.json')),
           'hosted_files': len(actual), 'original_hosted_files_preserved': 69,
           'original_preparation_files_preserved': 47, 'protected_paths': 1040, 'distinct_payloads': 695,
           'accepted_dependencies': 80, 'target_closure': 81,
           'checks': checks, 'check_count': len(checks), 'subject_imports': 0,
           'restorer_invocations': 0, 'compiler_calls': 0, 'checker_calls': 0,
           'network_calls': 0, 'provider_requests': 0, 'proof_calls': 0,
           'original_log_fetches': 0, 'original_decoder_calls': 0, 'artifact_downloads': 0,
           'ref_created': False}
raw = (json.dumps(receipt, indent=2) + '\n').encode()
with (ROOT / 'local_packet_readback.json').open('xb') as stream:
    stream.write(raw)
print(json.dumps({'status': receipt['status'], 'checks': len(checks), 'hosted_files': len(actual),
                  'receipt_sha256': sha(raw), 'proof_calls': 0, 'network_calls': 0}, indent=2))
