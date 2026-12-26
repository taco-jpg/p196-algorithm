#!/usr/bin/env python3
"""Read-only source and metadata validation; never import the target programs."""
import ast
import hashlib
import json
from pathlib import Path
import re
import sys

P = Path(sys.argv[1])
checks = []
def need(condition, label):
    if not condition:
        raise RuntimeError(label)
    checks.append(label)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def raw(name):
    return (P / name).read_bytes()
def data(name):
    return json.loads(raw(name))
def nodes(text):
    tree = ast.parse(text)
    result = {}
    def walk(items, prefix=''):
        for n in items:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                key = prefix + n.name
                result[key] = ast.get_source_segment(text, n)
                if isinstance(n, ast.ClassDef):
                    walk(n.body, key + '.')
    walk(tree.body)
    return result

plan = data('plan.json')
contract = data('compile_source/first_compile_contract.json')
inventory = data('compile_source/harness/import_inventory.json')
inputs = data('compile_source/harness/execution_inputs.json')
requirements = data('requirements.json')
base = data('history/accepted_joint_official/requirements.json')
old_inventory = data('history/accepted_joint_compile/import_inventory.json')
source_plan = data('history/source_preparation/endpoint_plan.json')
source_pins = data('history/source_preparation/accepted_import_pins.json')
root_source_review = data('compile_source/independent_source_API_review.json')
binding = data('dependency_binding.json')
contracts = data('acceptance_contracts.json')
need(plan['module_count'] == 1 and plan['endpoint_count'] == 4, 'one new target / four endpoints')
need(plan['accepted_dependencies'] == 83 and plan['target_closure'] == 84, 'actual 83 / 84 boundary')
need(plan['protected_paths'] == 1566 and plan['distinct_payloads'] == 855, 'actual 1566 / 855 boundary')
need(plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592 and plan['lean_threads'] == 1 and plan['stack_kib'] == 262144, 'original strict first-compile resources')
need(plan['official_replays'] == plan['old_import_compiles'] == plan['old_proof_replays'] == plan['native_queries'] == 0, 'new compile only scope')
need(plan['hosted_target_compile_limit'] == 1 and plan['actual_compile_receipt'] is None and plan['actual_object'] is None, 'actual new evidence remains unavailable')
for key, path in [
    ('harness_sha256', 'compile_source/harness/compile_new_module.py'),
    ('execution_inputs_sha256', 'compile_source/harness/execution_inputs.json'),
    ('inventory_sha256', 'compile_source/harness/import_inventory.json'),
    ('endpoint_plan_sha256', 'compile_source/harness/endpoint_plan.json'),
    ('compile_contract_sha256', 'compile_source/first_compile_contract.json'),
    ('dependency_guard_sha256', 'require_actual_dependencies.py'),
    ('dependency_binding_sha256', 'dependency_binding.json'),
    ('acceptance_contracts_sha256', 'acceptance_contracts.json'),
    ('requirements_sha256', 'requirements.json'),
    ('restorer_sha256', 'restore_inputs.py'),
    ('installer_sha256', 'install_new_source.py'),
    ('workflow_sha256', 'workflow.yml.draft'),
]:
    need(plan[key] == sha(raw(path)), 'exact plan input ' + path)
need(sha(raw('compile_source/ProfileTransitionImage.lean.txt')) == plan['source_sha256'] == '8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5', 'exact original reviewed Lean source')
need(len(raw('compile_source/ProfileTransitionImage.lean.txt')) == plan['source_bytes'] == 6143, 'original source size')
need(raw('compile_source/harness/endpoint_plan.json') == raw('history/source_preparation/endpoint_plan.json'), 'source endpoint plan exact')
need(plan['endpoints'] == source_plan['qualified_endpoints'] == root_source_review['qualified_endpoints'], 'four ordered reviewed endpoints')
need(source_plan['status'] == 'UNCOMPILED' and root_source_review['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_SOURCE_API', 'actual source schemas')
need(root_source_review['reviewed_commit'] == 'd5501c7cc2354a69cae92eb53c27b541fd35fd47', 'actual mathematical source commit')
need(root_source_review['compiler_calls'] == root_source_review['checker_calls'] == 0, 'source review grants no target verification')
text = raw('compile_source/ProfileTransitionImage.lean.txt').decode()
imports = [v for line in text.splitlines() if line.startswith('import ') for v in line.split('--', 1)[0].split()[1:] if v.startswith('P196.')]
need(imports == inventory['direct_imports'] == inventory['direct_p196_imports'] == source_pins['direct_p196_imports'], 'exact direct import')
printed = re.findall(r'^#print axioms (\S+)\s*$', text, re.M)
need(printed == source_plan['endpoints'], 'exact four source audit queries')
rows = {r['module']: r for r in inventory['modules']}
need(len(rows) == len(inventory['modules']) == 83, '83 unique accepted modules')
for row in old_inventory['modules']:
    need(rows[row['module']] == row, 'unchanged original import ' + row['module'])
need(len(old_inventory['modules']) == 82 and set(rows) - {r['module'] for r in old_inventory['modules']} == set(imports), 'only accepted Joint added')
reached = set()
todo = list(imports)
while todo:
    name = todo.pop()
    if name in reached:
        continue
    need(name in rows, 'graph module present ' + name)
    reached.add(name)
    todo.extend(rows[name]['direct_p196_imports'])
need(reached == set(rows) and plan['module'] not in reached, 'exact complete reachable import graph')
pairs = {name: {'source': row['source_sha256'], 'object': row['object_sha256']} for name, row in rows.items()}
need(pairs == source_pins['accepted_module_pins'], 'all accepted source-bound pairs match')
destinations = {r['path']: r for r in requirements['destinations']}
need(len(destinations) == len(requirements['destinations']) == 1566, 'unique restoration paths')
need(len(requirements['contents']) == 855, 'unique payload count')
for row in base['destinations']:
    need(destinations[row['path']] == row, 'unchanged original destination ' + row['path'])
for key, content in base['contents'].items():
    need(requirements['contents'][key] == content, 'unchanged original payload ' + key)
need(len(base['destinations']) == 1556 and len(base['contents']) == 848, 'complete original Joint restoration map retained')
need(requirements['artifacts'] == base['artifacts'] and requirements['runtime'] == base['runtime'], 'original artifact and runtime descriptors unchanged')
for path, row in destinations.items():
    content = requirements['contents'][row['content_key']]
    need(row['sha256'] == content['sha256'] == row['content_key'] and row['bytes'] == content['bytes'], 'bound payload ' + path)
need(set(requirements['contents']) == {r['content_key'] for r in destinations.values()}, 'no unreferenced payload added')
protected = {r['path']: r['sha256'] for r in inputs['protected_files']}
need(len(protected) == len(inputs['protected_files']) == 1566, 'unique compile protection map')
need(protected == {p: r['sha256'] for p, r in destinations.items()}, 'restoration exactly equals compile input map')
ROOT = requirements['workspace_root']
normalize = lambda name: name if name.startswith('/') else ROOT + '/' + name
for row in rows.values():
    need(protected[ROOT + '/' + row['source']] == row['source_sha256'] and protected[ROOT + '/' + row['object']] == row['object_sha256'], 'both imported files protected ' + row['module'])
desc = binding['groups']['joint']
evidence = {}
for role, d in desc.items():
    body = raw(d['path'])
    need(sha(body) == d['sha256'] and len(body) == d['bytes'], 'raw accepted role ' + role)
    evidence[role] = body
primary = json.loads(evidence['primary'])
official = json.loads(evidence['official'])
invocation = json.loads(evidence['invocation'])
compiled = json.loads(evidence['compile'])
acceptance = json.loads(evidence['independent_review'])
module = primary['modules'][0]
need(primary['status'] == official['status'] == invocation['status'] == 'PASS', 'genuine original accepted Joint')
need(type(primary['incomplete_modules']) is int and primary['incomplete_modules'] == 0, 'typed complete accepted primary')
need(primary['accepted_dependency_modules'] == 82 and primary['logical_module_count'] == 83, 'accepted parent closure')
need(module['first_official_replay'] is True and module['old_import_replays'] == module['source_recompiles_during_official_gate'] == 0, 'genuine first original parent verification')
need(module['compile_receipt_sha256'] == desc['compile']['sha256'] and module['official_receipt_sha256'] == desc['official']['sha256'] and module['invocation_receipt_sha256'] == desc['invocation']['sha256'], 'raw original receipt chain')
need(acceptance['primary_sha256'] == desc['primary']['sha256'] and acceptance['official_receipt_sha256'] == desc['official']['sha256'] and acceptance['invocation_receipt_sha256'] == desc['invocation']['sha256'], 'actual independent parent acceptance')
closure = dict(primary['accepted_module_pins'])
closure[module['module']] = {'source': module['source_sha256'], 'object': module['object_sha256']}
need(closure == pairs == official['before'] == official['after'] == invocation['expected_closure'], 'actual same-object parent closure supplies all 83 pairs')
need(primary['protected_inputs'] == invocation['protected_before'] == invocation['protected_after'], 'exact original 1701-key before/after map')
need(len(primary['protected_inputs']) == 1701 and len(compiled['protected_inputs_before']) == 1254, 'genuine prior protection counts')
need(compiled['protected_inputs_before'] == compiled['protected_inputs_after'] and compiled['protected_inputs_unchanged'] is True, 'genuine original compile protections')
for records in [primary['protected_inputs'], compiled['protected_inputs_before']]:
    for name, pin in records.items():
        need(protected[normalize(name)] == pin, 'preserved accepted protection ' + name)
expected = {r['path']: r['sha256'] for r in base['destinations']}
for role, d in desc.items():
    suffix = '.json' if role in {'primary','official','invocation','compile','independent_review'} else '.lean.txt' if role == 'audit_query' else '.log'
    expected[ROOT + '/profile_transition_image/first_compile/actual_dependency_evidence/joint/' + role + suffix] = d['sha256']
expected[ROOT + '/profile_transition_image/first_compile/source_api_review.json'] = plan['source_api_review_sha256']
need(protected == expected, 'exact 1556 plus nine plus one protection union')
new_source = ROOT + '/anchored_successor_normalization/native/lean/' + plan['module'].replace('.', '/') + '.lean'
need(new_source not in protected and new_source[:-5] + '.olean' not in protected, 'new target source/object never restored as accepted input')
new_runtime = ROOT + '/profile_transition_image/first_compile/hosted_runtime/'
need(not any(name.startswith(new_runtime) for name in protected), 'new runtime READY path disjoint from all old inputs')
query = ('import ' + module['module'] + '\n' + '\n'.join('#print axioms ' + e for e in module['endpoints']) + '\n').encode()
need(evidence['audit_query'] == query, 'original accepted audit query exact')
need(evidence['kernel_log'].decode().strip() == 'replaying ' + module['module'], 'original accepted kernel log exact')
need(official['steps'][0]['log_sha256'] == sha(evidence['kernel_log']) and official['steps'][1]['log_sha256'] == sha(evidence['audit_log']), 'original accepted stage logs exact')
need(compiled['compiler_log_sha256'] == sha(evidence['compiler_log']), 'original accepted compile log exact')
derivation = data('hosted_source_derivation.json')
unchanged = {}
for name, record in derivation['subjects'].items():
    parent = raw('history/accepted_loop_cut_hosted/' + name).decode()
    current = raw(name).decode()
    need(sha(parent.encode()) == record['parent_sha256'] and sha(current.encode()) == record['result_sha256'], 'derivative endpoints ' + name)
    result = parent
    for edit in record['edits']:
        need(sha(result.encode()) == edit['before_sha256'], 'forward preimage ' + name)
        for offset in reversed(edit['positions']):
            need(result[offset:offset + len(edit['old'])] == edit['old'], 'forward exact literal ' + name)
            result = result[:offset] + edit['new'] + result[offset + len(edit['old']):]
        need(sha(result.encode()) == edit['after_sha256'], 'forward result ' + name)
    need(result == current, 'complete forward derivative ' + name)
    for edit in reversed(record['edits']):
        for offset in reversed(edit['result_positions']):
            need(result[offset:offset + len(edit['new'])] == edit['new'], 'inverse exact literal ' + name)
            result = result[:offset] + edit['old'] + result[offset + len(edit['new']):]
    need(result == parent, 'complete inverse derivative ' + name)
    need(record['operation_count'] == len(record['edits']) and record['replacement_count'] == sum(len(e['positions']) for e in record['edits']), 'exact derivative counters ' + name)
    if name.endswith('.py'):
        old_nodes, new_nodes = nodes(parent), nodes(current)
        unchanged[name] = [n for n in old_nodes if n in new_nodes and old_nodes[n] == new_nodes[n]]
need('Restorer.blob_response' in unchanged['restore_inputs.py'] and 'Restorer.blob' in unchanged['restore_inputs.py'], 'accepted bounded transport/request bodies unchanged')
need('audit' in unchanged['require_actual_dependencies.py'], 'accepted empty-axiom parser unchanged')
need(sha(raw('helpers/download_bootstrap_artifacts.py')) == plan['artifact_downloader_sha256'], 'unchanged strict downloader')
need(sha(raw('helpers/restore_runtime_portable.py')) == plan['runtime_restorer_sha256'], 'unchanged runtime-only restorer')
for r in plan['compile_source_files']:
    need(sha(raw('compile_source/' + r['path'])) == r['sha256'] and len(raw('compile_source/' + r['path'])) == r['bytes'], 'exact compile source ' + r['path'])
need('toolchain/lean-4.19.0-linux/bin/lean' in raw('run_first_compile.py').decode(), 'exact Lean version remains 4.19.0')
need('git_blob_transport_attempts.log' in raw('restore_inputs.py').decode() and 'hosted_first_compile/*.log' in raw('workflow.yml.draft').decode(), 'complete bounded transport trace retained')
for name in ['compile_source/harness/compile_new_module.py','install_new_source.py','restore_inputs.py','run_first_compile.py','require_actual_dependencies.py','print_retained_diagnostics.py']:
    ast.parse(raw(name).decode())
    need(True, 'syntax only parse ' + name)
result = {'schema':'p196-transition-image-hosted-source-metadata-readback-v1','status':'PASS_SOURCE_METADATA_ONLY',
    'check_count':len(checks),'checks':checks,'unchanged_source_functions':unchanged,
    'module_count':1,'endpoint_count':4,'accepted_dependencies':83,'target_closure':84,'protected_paths':1566,'distinct_payloads':855,
    'source_sha256':plan['source_sha256'],'source_program_imports':0,'target_program_invocations':0,'compiler_calls':0,
    'checker_calls':0,'restorations':0,'archive_calls':0,'controls':0,'native_queries':0}
out = P / 'source_metadata_readback.json'
with out.open('x') as stream:
    json.dump(result, stream, indent=2)
    stream.write('\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'sha256':sha(out.read_bytes()),'bytes':out.stat().st_size,
    'unchanged_functions':{k:len(v) for k,v in unchanged.items()},'target_calls':0}))
