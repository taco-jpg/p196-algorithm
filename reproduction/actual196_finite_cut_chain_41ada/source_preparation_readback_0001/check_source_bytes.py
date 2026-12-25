#!/usr/bin/env python3
"""Read-only source identities and exact text inverses; no subject import, AST, or proof."""
from pathlib import Path
import hashlib
import json

P = Path('/workspace/scratch/41adaf5a294f/profile_cut_chain/first_batch_preparation_0001')
OUT = Path('/workspace/scratch/41adaf5a294f/profile_cut_chain/source_readback_0001')
checks = []
def check(ok, label):
    checks.append({'name': label, 'pass': bool(ok)})
    if not ok:
        raise RuntimeError(label)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def raw(path):
    return (P / path).read_bytes()
def text(path):
    return raw(path).decode()
def obj(path):
    return json.loads(raw(path))
manifest = obj('source_manifest.json')
actual = {str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}
expected = {r['path'] for r in manifest['files']} | {'source_manifest.json'}
check(actual == expected and len(actual) == 59, 'All 59 source files, no undeclared file')
for row in manifest['files']:
    data = raw(row['path'])
    check(len(data) == row['bytes'] and sha(data) == row['sha256'], 'Raw identity: ' + row['path'])
plan = obj('plan.unbound.json')
check(plan['status'] == 'INERT_PENDING_GENUINE_LOOP_CUT_ACCEPTANCE' and plan['actual_loop_acceptance'] is None,
      'Actual LoopCut acceptance remains unbound')
check([s['endpoint_count'] for s in plan['stages']] == [4,3,4] and plan['endpoint_count'] == 11,
      'Fixed three-module eleven-endpoint scope')
check([s['accepted_dependency_count'] for s in plan['stages']] == [81,82,83] and
      [s['closure_count'] for s in plan['stages']] == [82,83,84], 'Sequential exact scope')
for row in plan['frozen_source_files']:
    check(sha(raw(row['path'])) == row['sha256'] and len(raw(row['path'])) == row['bytes'],
          'Frozen renderer input: ' + row['path'])
parents = {
 'compile': 'history/cut_exactness_unbound/compile_new_module.py.template',
 'official': 'history/reviewed_loop_run_first_replay.py.template'}
for stage in plan['stages']:
    for role in ('compile','official'):
        d = obj('derivations/' + stage['name'] + '_' + role + '.json')
        parent = text(parents[role])
        path = 'templates/' + stage['name'] + '/' + ('compile_new_module.py.template' if role == 'compile' else 'run_first_replay.py.template')
        current = parent
        check(sha(parent.encode()) == d['parent_sha256'], 'Original ' + stage['name'] + ' ' + role)
        for i,e in enumerate(d['edits']):
            check(current.count(e['before']) == e['occurrences'], 'Exact multiplicity ' + stage['name'] + role + str(i))
            check(sha(current.encode()) == e['before_sha256'], 'Before digest ' + stage['name'] + role + str(i))
            current = current.replace(e['before'],e['after'])
            check(sha(current.encode()) == e['after_sha256'], 'After digest ' + stage['name'] + role + str(i))
        check(current == text(path), 'Exact forward ' + stage['name'] + role)
        for e in reversed(d['edits']):
            for position in reversed(e['result_positions']):
                check(current[position:position+len(e['after'])] == e['after'], 'Inverse substring ' + stage['name'] + role)
                current = current[:position] + e['before'] + current[position+len(e['after']):]
        check(current == parent, 'Exact full inverse ' + stage['name'] + role)

for name,parent_path,output_path in [
    ('restorer','history/accepted_loop_restore_inputs.py','templates/restore_inputs.py.template'),
    ('diagnostic','history/accepted_loop_print_retained_diagnostics.py','print_retained_diagnostics.py')]:
    d = obj('derivations/' + name + '.json')
    parent = text(parent_path)
    current = parent
    check(sha(parent.encode()) == d['parent_sha256'], 'Original ' + name)
    for i,e in enumerate(d['edits']):
        check(current.count(e['before']) == e['occurrences'], 'Exact multiplicity ' + name + str(i))
        check(sha(current.encode()) == e['before_sha256'], 'Before digest ' + name + str(i))
        current = current.replace(e['before'],e['after'])
        check(sha(current.encode()) == e['after_sha256'], 'After digest ' + name + str(i))
    check(current == text(output_path), 'Exact forward ' + name)
    for e in reversed(d['edits']):
        for position in reversed(e['result_positions']):
            check(current[position:position+len(e['after'])] == e['after'], 'Inverse substring ' + name)
            current = current[:position] + e['before'] + current[position+len(e['after']):]
    check(current == parent, 'Exact full inverse ' + name)
reuse = obj('derivations/coordinator_reuse.json')
parent = raw('history/accepted_loop_run_first_compile.py')
coordinator = raw('templates/run_fixed_batch.py.template')
check(sha(parent) == reuse['parent_source_sha256'], 'Original coordinator')
check(sha(coordinator) == reuse['output_template_sha256'], 'Frozen coordinator')
for row in reuse['inherited_unchanged_helpers']:
    start = parent.index(('def ' + row['name'] + '(').encode())
    body = parent[start:start+row['bytes']]
    check(sha(body) == row['sha256'] and body in coordinator, 'Unchanged helper: ' + row['name'])
check(sha(raw('replay_owned_module.py')) == '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c',
      'Unchanged accepted same-object helper')
contract = obj('binding_contract.unbound.json')
check(all(contract[x] is None for x in ('actual_full_primary','actual_original_official_receipt',
    'actual_original_invocation','actual_root_independent_acceptance','actual_base_protection_map')),
    'No future acceptance fabricated')
check(contract['stage_future_objects'] == [None,None,None] and
      contract['stage_future_receipts'] == [None,None,None], 'Future stage evidence unbound')
check(contract['runtime_binding_record_is_independent_review'] is False,
    'Runtime binding explicitly distinguished from independent review')
check('not_an_independent_review' in text('batch_binding.py') and
      'BOUND_TO_ORIGINAL_ROOT_REVIEWED_FIXED_BATCH' in text('batch_binding.py'),
      'Pinned runtime authorization names explicit')
check('verification_basis' in coordinator.decode() and
      'ROOT_ACCEPTED_BASE_PLUS_GENUINE_SAME_BATCH_KERNEL_AND_AUDITS' in coordinator.decode() and
      'new_predecessors_external_independent_acceptance' in coordinator.decode(),
      'Same-batch predecessor classification explicit')
workflow = text('workflow.yml.draft')
check('contents: read' in workflow and 'actions: read' in workflow and
      'cancel-in-progress: false' in workflow and 'timeout-minutes: 180' in workflow,
      'Read-only hosted draft and unchanged per-proof caps')
check(not any(p.startswith('.github/') for p in actual), 'No active workflow in inert packet')
check('separator_valid_for_native_DFA' in text('sources/ProfileCutSeparator.lean.txt') and
      'separator_valid_for_same_start' not in text('sources/ProfileCutSeparator.lean.txt'),
      'Fixed-start reviewed Separator successor')
check(plan['module_count'] == 3 and len(plan['stages']) == 3, 'No added target')
OUT.mkdir(parents=True, exist_ok=True)
result = {'schema':'p196-fixed-cut-chain-source-identity-readback-v1',
    'status':'PASS_SOURCE_IDENTITY_AND_INVERSE_READBACK_ONLY',
    'source_manifest_sha256':sha(raw('source_manifest.json')),
    'source_file_count':len(actual),'source_bytes':sum(len(raw(p)) for p in actual),
    'checks_count':len(checks),'all_checks_passed':all(x['pass'] for x in checks),
    'program_sha256':sha(Path(__file__).read_bytes()),
    'independent_review':False,'renderer_calls':0,'AST_calls':0,
    'restorer_calls':0,'compiler_calls':0,'checker_calls':0,'proof_calls':0,
    'control_calls':0,'native_queries':0,'branch_or_workflow_activations':0}
(OUT/'checks.json').write_text(json.dumps(checks,indent=2)+'\n')
(OUT/'readback.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,sort_keys=True))

