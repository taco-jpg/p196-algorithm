from pathlib import Path
import hashlib
import json

OUT = Path(__file__).resolve().parent
BASE = Path('/tmp/p196_rank_exactness_inventory_path_repair_0001/hosted_first_official')
HISTORY = BASE / 'history/inventory_path_repair_0001'
inputs = json.loads((OUT / 'review_inputs.json').read_bytes())
checks = []
def need(ok, label):
    if not ok:
        raise ValueError(label)
    checks.append({'name': label, 'pass': True})
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def git(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def raw(path):
    need(path.is_file() and not path.is_symlink(), 'Regular reviewed file ' + str(path.relative_to(BASE)))
    return path.read_bytes()
def read(path):
    return json.loads(raw(path))
def entries(tree):
    need(tree['truncated'] is False, 'Complete scoped tree ' + tree['sha'])
    return {r['path']: r for r in tree['tree'] if r['type'] == 'blob'}

original = entries(inputs['original_compile_tree'])
current = entries(inputs['current_compile_tree'])
remote = entries(inputs['current_official_tree'])
need(len(original) == 120 and len(current) == 122 and len(remote) == 72, 'Exact scoped source tree counts')
local = {str(p.relative_to(BASE)): p for p in BASE.rglob('*') if p.is_file()}
need(set(local) == set(remote), 'All seventy-two current hosted paths are present exactly')
identity_rows = []
for name, path in local.items():
    body = raw(path)
    need(len(body) == remote[name]['size'] and git(body) == remote[name]['sha'],
         'Exact current remote Git identity ' + name)
    identity_rows.append({'path': name, 'sha256': sha(body), 'bytes': len(body), 'git_blob': git(body)})

inventory_raw = raw(BASE / 'history/parent_source_inventory.json')
old_inventory_raw = raw(HISTORY / 'history/parent_source_inventory.json')
inventory, old_inventory = json.loads(inventory_raw), json.loads(old_inventory_raw)
need(inventory['commit'] == old_inventory['commit'] == inputs['original_source_commit'], 'Exact original compile source identity')
need(inventory['prefix'] == old_inventory['prefix'] ==
     'reproduction/actual196_profile_rank_exactness_41ada/hosted_first_compile',
     'Exact original compile source prefix')
rows, old_rows = inventory['files'], old_inventory['files']
need(len(rows) == len(old_rows) == 120 and len({r['path'] for r in rows}) == 120,
     'Exactly one path for each of 120 original rows')
need({r['path'] for r in rows} == set(original), 'Exact complete original path set')
for index, (new, old) in enumerate(zip(rows, old_rows)):
    need(set(new) == set(old) | {'path'} and 'path' not in old,
         'Only missing path member added at row ' + str(index))
    need({k:v for k,v in new.items() if k != 'path'} == old,
         'Original ordered Git/hash/size fields unchanged at row ' + str(index))
    name = new['path']
    need(new['git_blob'] == original[name]['sha'] == current[name]['sha'] and
         new['bytes'] == original[name]['size'] == current[name]['size'],
         'Original and current tree identity ' + name)
restored = dict(inventory)
restored['files'] = [{k:v for k,v in r.items() if k != 'path'} for r in rows]
need((json.dumps(restored, indent=2) + '\n').encode() == old_inventory_raw,
     'Exact inverse removes only the 120 new path fields')
need(set(current) - set(original) == {'dispatch.json', 'independent_hosted_review.json'},
     'Only original compile activation metadata adds two current paths')

compile_manifest_raw = inputs['original_compile_manifest_raw'].encode()
need(git(compile_manifest_raw) == inputs['original_compile_manifest_blob'] ==
     original['source_manifest.json']['sha'], 'Original compile manifest raw Git identity')
compile_manifest = json.loads(compile_manifest_raw)
need(len(compile_manifest['files']) == 119, 'Original manifest covers 119 payload files')
by_path = {r['path']: r for r in rows}
for r in compile_manifest['files']:
    need(r['sha256'] == by_path[r['path']]['sha256'] and r['bytes'] == by_path[r['path']]['bytes'],
         'Original source manifest SHA and size ' + r['path'])
need(by_path['source_manifest.json']['sha256'] == sha(compile_manifest_raw) and
     by_path['source_manifest.json']['bytes'] == len(compile_manifest_raw),
     'Original manifest self supplies the 120th row')

manifest = read(BASE / 'source_manifest.json')
old_manifest = read(HISTORY / 'source_manifest.json')
need(len(manifest['files']) == 71 and len(old_manifest['files']) == 61,
     'Exact new and preserved source manifest counts')
need({r['path'] for r in manifest['files']} == set(local) - {'source_manifest.json'},
     'Current manifest covers all current payloads')
for r in manifest['files']:
    body = raw(BASE / r['path'])
    need(sha(body) == r['sha256'] and len(body) == r['bytes'], 'Current manifest body ' + r['path'])

repair = read(BASE / 'inventory_path_repair.json')
changed = set(repair['changed_current_paths'])
expected_changed = {'history/parent_source_inventory.json', 'plan.json', 'run_first_official.py',
                    'derivations/coordinator.json', 'derivations/plan.json',
                    'source_preparation.json', 'review_binding.json',
                    'source_metadata_readback.json', 'source_manifest.json'}
need(changed == expected_changed and len(changed) == 9, 'Exact nine retained original files')
for r in old_manifest['files']:
    path = HISTORY / r['path'] if r['path'] in changed else BASE / r['path']
    body = raw(path)
    need(sha(body) == r['sha256'] and len(body) == r['bytes'],
         'Preserved original hosted payload ' + r['path'])
need({str(p.relative_to(HISTORY)) for p in HISTORY.rglob('*') if p.is_file()} == changed,
     'History contains exactly all nine old originals')
need(set(local) == {r['path'] for r in old_manifest['files']} |
     {'source_manifest.json', 'inventory_path_repair.json'} |
     {'history/inventory_path_repair_0001/' + p for p in changed},
     'No other hosted source path added or removed')
need(sha(old_inventory_raw) == repair['inventory_before']['sha256'] and
     sha(inventory_raw) == repair['inventory_after']['sha256'],
     'Repair record binds exact before and after inventories')

old_plan_raw, plan_raw = raw(HISTORY / 'plan.json'), raw(BASE / 'plan.json')
old_plan, plan = json.loads(old_plan_raw), json.loads(plan_raw)
need(old_plan_raw.count(sha(old_inventory_raw).encode()) == 1 and
     old_plan_raw.replace(sha(old_inventory_raw).encode(), sha(inventory_raw).encode()) == plan_raw,
     'Only hosted parent_source_inventory_sha256 changes')
need(plan['parent_source_inventory_sha256'] == sha(inventory_raw), 'Hosted plan consumes the corrected inventory')
old_code, code = raw(HISTORY / 'run_first_official.py'), raw(BASE / 'run_first_official.py')
before = ("PLAN_SHA = '" + sha(old_plan_raw) + "'").encode()
after = ("PLAN_SHA = '" + sha(plan_raw) + "'").encode()
need(old_code.count(before) == 1 and old_code.replace(before, after) == code,
     'Sole executable correction is the PLAN_SHA literal')
need(code.replace(after, before) == old_code, 'Complete coordinator byte inverse')
context = code.decode().split('def context(', 1)[1].split('\ndef ', 1)[0]
need("row['path']" in context and "parent_source_inventory_sha256" in context,
     'Existing context consumes the newly complete path records')
need("len(parent_inventory['files']) == 120" in context or "len(parent_inventory['files']) == int('120')" in context,
     'Existing context retains its exact 120-row bound')
delta = repair['coordinator_delta']
need(delta['operation_count'] == len(delta['edits']) == 1 and
     delta['parent_sha256'] == sha(old_code) and delta['output_sha256'] == sha(code),
     'Exact narrow coordinator derivation pins')
edit = delta['edits'][0]
need(edit['before'].encode() == before and edit['after'].encode() == after and
     edit['positions'] == [old_code.index(before)] and edit['result_positions'] == [code.index(after)],
     'Exact single literal positions')
current_derivation = read(BASE / 'derivations/coordinator.json')
prior_derivation = read(HISTORY / 'derivations/coordinator.json')
need(current_derivation['operation_count'] == prior_derivation['operation_count'] + 1 and
     current_derivation['edits'][:-1] == prior_derivation['edits'] and
     current_derivation['edits'][-1] == edit and current_derivation['output_sha256'] == sha(code),
     'Cumulative coordinator derivation preserves all earlier edits')

for r in repair['unchanged_execution_files']:
    body = raw(BASE / r['path'])
    need(sha(body) == r['sha256'] and len(body) == r['bytes'], 'Unchanged execution input ' + r['path'])
strict_raw = raw(BASE / 'expected/plan.json')
strict = json.loads(strict_raw)
requirements_raw = raw(BASE / 'requirements.json')
requirements = json.loads(requirements_raw)
imports = read(BASE / 'reference/import_inventory.json')
need(sha(strict_raw) == plan['official_plan_sha256'] and
     sha(requirements_raw) == plan['requirements_sha256'], 'Unchanged strict plan and restoration requirements')
need(len(strict['files']) == 1438 and len(strict['accepted_module_pins']) == 81 and
     len(imports['modules']) == 81 and plan['target_closure'] == 82, 'Unchanged 1438-plan/81-import/82-closure scope')
guards = dict(strict['files'])
for r in imports['modules']:
    for path_key, pin_key in [('source','source_sha256'),('object','object_sha256')]:
        key = '/workspace/scratch/41adaf5a294f/' + r[path_key]
        need(key not in guards, 'Distinct retained imported protection key ' + key)
        guards[key] = r[pin_key]
need(len(guards) == plan['actual_official_expected_protection_entries'] == 1600,
     'All 1600 original official guard keys remain bound')
need(len(requirements['destinations']) == plan['protected_paths'] == 1454 and
     len(requirements['contents']) == plan['distinct_payloads'] == 924 and
     plan['original_protected_paths'] == 1180 and plan['original_compile_protection_entries'] == 1181,
     'Unchanged restoration and original compile protection scopes')
need(plan['freezer_sha256'] == old_plan['freezer_sha256'] ==
     '8f7072ac1377fb514ac4a3f82a1932e0aa18cc5add6c5ef6828550e1e475cf32' and
     plan['helper_sha256'] == '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c',
     'Accepted freezer and unchanged helper pins retained')
freezer_review = raw(BASE / 'independent_freezer_source_review.json')
need(sha(freezer_review) == inputs['previous_freezer_review']['sha256'],
     'Prior 4909-check freezer review adopted without repetition')
need(plan['source_recompiles'] == plan['old_import_compiles'] == plan['old_proof_replays'] == 0 and
     plan['per_stage_timeout_seconds'] == 1200 and plan['address_space_limit_bytes'] == 8589934592,
     'Unchanged no-recompile scope and strict limits')
need(plan['actual_freezer_receipt'] is None and plan['actual_official_run'] is None and
     plan['actual_official_receipt'] is None, 'No fabricated new execution result')

summary = {
 'schema': 'p196-rank-exactness-inventory-path-peer-review-v1',
 'status': 'PASS_PROFILE_RANK_EXACTNESS_INVENTORY_PATH_REPAIR_SOURCE',
 'reviewed_commit': inputs['corrected_commit'], 'readback_child': inputs['readback_child'],
 'original_compile_source_commit': inputs['original_source_commit'],
 'original_compile_tree': inputs['original_compile_tree']['sha'],
 'current_compile_tree': inputs['current_compile_tree']['sha'],
 'current_hosted_tree': inputs['current_official_tree']['sha'],
 'module': plan['module'], 'module_count': 1, 'endpoint_count': 3,
 'original_paths': 120, 'current_compile_files': 122, 'current_hosted_files': 72,
 'retained_original_files': 9, 'hosted_plan_sha256': sha(plan_raw),
 'coordinator_sha256': sha(code), 'source_manifest_sha256': sha(raw(BASE / 'source_manifest.json')),
 'parent_source_inventory_sha256': sha(inventory_raw),
 'restorer_sha256': plan['restorer_sha256'], 'requirements_sha256': plan['requirements_sha256'],
 'workflow_sha256': plan['workflow_sha256'], 'freezer_sha256': plan['freezer_sha256'],
 'strict_plan_sha256': plan['official_plan_sha256'], 'wrapper_sha256': plan['wrapper_sha256'],
 'helper_sha256': plan['helper_sha256'], 'harness_sha256': plan['harness_sha256'],
 'execution_inputs_sha256': plan['execution_inputs_sha256'],
 'source_sha256': plan['source_sha256'], 'object_sha256': plan['object_sha256'],
 'compile_receipt_sha256': plan['compile_receipt_sha256'],
 'accepted_dependencies': 81, 'target_closure': 82,
 'restoration_paths': 1454, 'original_protected_paths': 1180,
 'original_compile_protection_entries': 1181, 'official_protection_entries': 1600,
 'distinct_payloads': 924, 'strict_plan_files': 1438,
 'exact_inventory_inverse': True, 'single_coordinator_hash_literal': True,
 'prior_freezer_review_adopted': inputs['previous_freezer_review'],
 'check_count': len(checks), 'scoped_tree_reads': 3, 'source_program_calls': 0,
 'AST_calls': 0, 'freezer_calls': 0, 'restoration_calls': 0, 'compiler_calls': 0,
 'checker_calls': 0, 'proof_calls': 0, 'original_log_reads': 0, 'archive_reads': 0,
 'ref_changes': 0, 'final_execution_review_remains_root_owned': True}
outputs = {'independent_review.json': summary,
           'metadata_checks.json': {'status': 'PASS', 'checks': checks, 'check_count': len(checks)},
           'source_identity_readback.json': {'status': 'PASS_EXACT_SCOPED_SOURCE_IDENTITIES',
             'hosted_files': identity_rows, 'original_source_inventory': rows,
             'additional_current_compile_files': [current[p] for p in sorted(set(current)-set(original))]}}
for name, value in outputs.items():
    body = (json.dumps(value, indent=2) + '\n').encode()
    with (OUT / name).open('xb') as stream:
        stream.write(body)
print(json.dumps({'status': summary['status'], 'checks': len(checks),
                  'review_sha256': sha((OUT / 'independent_review.json').read_bytes()),
                  'source_program_calls': 0, 'proof_calls': 0}, indent=2))
