"""Independent JSON/text-only review. Never imports or evaluates subject source."""
import collections, hashlib, json, pathlib, re, sys, traceback

BASE = pathlib.Path(__file__).parent
ROOT = '/workspace/scratch/41adaf5a294f'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness'
SUBJECT = 'd01cb3cc30b27664bd79c54db104a5d210cd3f5c'
SOURCE = '23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1'
OLD_SOURCE = '15cca6f24d7ae5316a67ff2dc48471ba70b381642c5c321cd61069e0d1611428'
COUNTS = collections.Counter()
RECORDS = {}
for file in sorted(BASE.glob('input_*.json')):
    part = json.loads(file.read_text())
    for name, value in part.items():
        if name in RECORDS and RECORDS[name] != value:
            raise ValueError('Conflicting retained input: ' + name)
        RECORDS[name] = value

def check(condition, group, label):
    if not condition:
        raise AssertionError(group + ': ' + label)
    COUNTS[group] += 1

def H(raw):
    if isinstance(raw, str):
        raw = raw.encode('utf-8')
    return hashlib.sha256(raw).hexdigest()

def G(raw):
    if isinstance(raw, str):
        raw = raw.encode('utf-8')
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def J(name):
    return json.loads(RECORDS[name])

def occurrences(text, needle):
    out, start = [], 0
    while True:
        i = text.find(needle, start)
        if i < 0:
            return out
        out.append(i)
        start = i + len(needle)

def function_blocks(text):
    lines = text.splitlines(keepends=True)
    starts = []
    offset = 0
    for line in lines:
        match = re.match(r'^( *)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b', line)
        if match:
            starts.append((offset, len(match[1]), match[2], match[3]))
        offset += len(line)
    blocks = {}
    for index, (start, indent, kind, name) in enumerate(starts):
        end = next((p for p, n, _, _ in starts[index+1:] if n <= indent), len(text))
        footer = re.search(r'^if __name__\s*==', text[start:end], re.M)
        if footer:
            end = start + footer.start()
        block = text[start:end]
        blocks[f'{indent}:{kind}:{name}'] = block[:-1] if block.endswith('\n') else block
    return blocks

def identity(raw, desc, group, label):
    check(len(raw.encode()) == desc['bytes'], group, label + ' byte length')
    check(H(raw) == desc['sha256'], group, label + ' SHA256')
    if 'git_blob' in desc:
        check(G(raw) == desc['git_blob'], group, label + ' Git blob')

def main():
    manifest, request, tree, commit = map(J, ['source_manifest.json', 'review_request.json', '_metadata/scoped_tree.json', '_metadata/commit.json'])
    files = {row['path']: row for row in manifest['files']}
    actual_tree = {row['path']: row for row in tree['tree'] if row['type'] == 'blob'}
    check(commit['sha'] == SUBJECT, 'publication', 'exact reviewed commit')
    check(commit['tree']['sha'] == '16045d3f2c236c1b9b44e8c0c1af0c2d6b023ac4', 'publication', 'exact root tree')
    check([p['sha'] for p in commit['parents']] == ['7ecd8e43ee21d1a86ef5142e94a947e143a010e5'], 'publication', 'single preserved source-review parent')
    check(tree['sha'] == 'e7765d0bda93dd79f1f5d87fffab645c5d70d9e2' and not tree['truncated'], 'publication', 'complete scoped tree')
    check(len(files) == len(manifest['files']) == 394 and len(actual_tree) == 395, 'publication', '394 rows and 395 actual files')
    check(set(files) | {'source_manifest.json'} == set(actual_tree), 'publication', 'complete manifest paths')
    for path, row in files.items():
        check(actual_tree[path]['sha'] == row['git_blob'], 'publication', path + ' Git identity')
        check(actual_tree[path]['size'] == row['bytes'], 'publication', path + ' byte size')
    check(G(RECORDS['source_manifest.json']) == actual_tree['source_manifest.json']['sha'], 'publication', 'manifest raw Git')
    check(request['source_manifest']['path'] == 'source_manifest.json' and H(RECORDS['source_manifest.json']) == '56cff2ba0bb1da6de6f2c72b05c0afbfcbd3cdfc39658fd0d71a9c9f85ccf49f', 'publication', 'actual immutable manifest SHA without self-reference')
    raw_by_sha = {}
    for name, raw in RECORDS.items():
        raw_by_sha.setdefault(H(raw), raw)
        if name in files:
            identity(raw, files[name], 'raw_inputs', name)
    alias_count = 0
    for name, row in files.items():
        if row['sha256'] in raw_by_sha:
            raw = raw_by_sha[row['sha256']]
            identity(raw, row, 'retained_aliases', name)
            RECORDS.setdefault(name, raw)
            alias_count += 1

    plan, inv, inp, reqs = map(J, ['plan.json', 'compile_source/harness/import_inventory.json', 'compile_source/harness/execution_inputs.json', 'requirements.json'])
    old_inp = J('prior_failed_compile/original_execution_inputs.json')
    old_req = J('history/original_first_compile/requirements.json')
    parent_manifest = J('history/original_first_compile/source_manifest.json')
    parent_files = {x['path']: x for x in parent_manifest['files']}
    for path, row in parent_files.items():
        retained = files['history/original_first_compile/' + path]
        check((retained['git_blob'], retained['sha256'], retained['bytes']) ==
              (row['git_blob'], row['sha256'], row['bytes']), 'original_source_custody', path)
    check(len(parent_files) + 1 == 159, 'original_source_custody', 'all 159 original source paths')
    source_manifest = J('_retained/source_packet_manifest.json')
    source_files = {row['path']: row for row in source_manifest['files']}
    source_files['source_manifest.json'] = dict(path='source_manifest.json', git_blob=G(RECORDS['_retained/source_packet_manifest.json']), sha256=H(RECORDS['_retained/source_packet_manifest.json']), bytes=len(RECORDS['_retained/source_packet_manifest.json'].encode()))
    source_tree = {row['path']:row for row in J('_retained/source_scoped_tree.json')['tree'] if row['type']=='blob'}
    parent_inventory = J('history/parent_source_inventory.json')
    check(parent_inventory['commit'] == plan['compile_preparation_commit'] == 'cf2cfed3dc457279019af4e2ea34dd945b4b2538', 'source_preparation', 'genuine repaired commit')
    check(parent_inventory['prefix'] == plan['parent_source_prefix'], 'source_preparation', 'exact source prefix')
    check(len(parent_inventory['files']) == len(source_files) == 56, 'source_preparation', 'all 56 source paths')
    for row in parent_inventory['files']:
        check('path' in row and row['path'] in source_files, 'source_preparation', 'actual source path')
        known = source_files[row['path']]
        check(all(row[k] == known[k] for k in ('sha256', 'bytes')) and row['git_blob'] == source_tree[row['path']]['sha'], 'source_preparation', row['path'])
        retained = files['history/source_preparation/' + row['path']]
        check(all(retained[k] == row[k] for k in ('git_blob', 'sha256', 'bytes')), 'source_preparation', 'retained ' + row['path'])

    deriv = J('source_derivation_summary.json')
    operations = replacements = 0
    for row in deriv['operational_sources']:
        path = row['path']; parent = RECORDS['history/original_first_compile/' + path]; current = RECORDS[path]
        chain = J(row['derivation']); value = parent
        check(H(parent) == chain['parent_sha256'] == row['parent_sha256'], 'derivations', path + ' parent')
        for op in chain['operations']:
            check(H(value) == op['input_sha256'], 'derivations', path + ' intermediate input')
            check(occurrences(value, op['from']) == op['positions_in_input'], 'derivations', path + ' exact input positions')
            check(value.count(op['from']) == op['count'], 'derivations', path + ' exact substitution count')
            value = value.replace(op['from'], op['to'])
            check(H(value) == op['output_sha256'], 'derivations', path + ' intermediate output')
            for pos in op['positions_in_output']:
                check(value[pos:pos+len(op['to'])] == op['to'], 'derivations', path + ' output location')
            operations += 1; replacements += op['count']
        check(value == current and H(value) == row['source_sha256'] == chain['source_sha256'], 'derivations', path + ' complete forward')
        for op in reversed(chain['operations']):
            check(H(value) == op['output_sha256'], 'derivations', path + ' reverse output')
            for pos in reversed(op['positions_in_output']):
                check(value[pos:pos+len(op['to'])] == op['to'], 'derivations', path + ' reverse slice')
                value = value[:pos] + op['from'] + value[pos+len(op['to']):]
            check(H(value) == op['input_sha256'], 'derivations', path + ' reverse input')
        check(value == parent, 'derivations', path + ' complete inverse')
    check((operations, replacements) == (44, 64), 'derivations', 'exact seven-source totals')
    for row in deriv['unchanged_function_or_class_blocks']:
        current = function_blocks(RECORDS[row['path']])[row['name']]
        old = function_blocks(RECORDS['history/original_first_compile/' + row['path']])[row['name']]
        check(current == old, 'unchanged_blocks', row['path'] + ':' + row['name'])
        check(H(current) == row['sha256'] and len(current.encode()) == row['bytes'], 'unchanged_blocks', row['name'] + ' whole textual span')
    check(len(deriv['unchanged_function_or_class_blocks']) == 47, 'unchanged_blocks', 'all 47 retained blocks')

    pin_files = {'plan_sha256':'plan.json','coordinator_sha256':'run_first_compile.py','restorer_sha256':'restore_inputs.py','installer_sha256':'install_new_source.py','requirements_sha256':'requirements.json','harness_sha256':'compile_source/harness/compile_new_module.py','execution_inputs_sha256':'compile_source/harness/execution_inputs.json','workflow_sha256':'workflow.yml.draft','dependency_guard_sha256':'require_actual_dependencies.py','dependency_binding_sha256':'dependency_binding.json','compile_contract_sha256':'compile_source/first_compile_contract.json','acceptance_contracts_sha256':'acceptance_contracts.json','source_API_review_sha256':'compile_source/independent_source_API_review.json'}
    for key, path in pin_files.items():
        check(H(RECORDS[path]) == request['expected_fields'][key], 'named_pins', key)
        if key in plan:
            check(plan[key] == H(RECORDS[path]), 'named_pins', 'plan.' + key)
    for key, path in [('inventory_sha256','compile_source/harness/import_inventory.json'),('endpoint_plan_sha256','compile_source/harness/endpoint_plan.json'),('parent_source_inventory_sha256','history/parent_source_inventory.json')]:
        check(plan[key] == H(RECORDS[path]), 'named_pins', key)
    coordinator, restorer, guard, installer, harness = (RECORDS[n] for n in ['run_first_compile.py','restore_inputs.py','require_actual_dependencies.py','install_new_source.py','compile_source/harness/compile_new_module.py'])
    check(re.search(r"PLAN_SHA = '([0-9a-f]{64})'", coordinator)[1] == H(RECORDS['plan.json']), 'named_pins', 'coordinator plan literal')
    check(re.search(r"REQUIREMENTS_SHA = '([0-9a-f]{64})'", restorer)[1] == H(RECORDS['requirements.json']), 'named_pins', 'restorer requirements literal')
    check(coordinator.count("plan['source_sha256'], 4137)") == 2 and "plan['source_sha256'], 4111)" not in coordinator, 'source_size_gates', 'both source-byte gates corrected')
    for container in [plan, inv, inp, J('compile_source/first_compile_contract.json')]:
        check(container['source_sha256'] == SOURCE, 'source_headers', 'current source hash')
        check(container['source_bytes'] == 4137, 'source_headers', 'current source bytes')
    source_inv = J('history/source_preparation/import_inventory.json')
    source_peer = J('compile_source/independent_source_API_review.json')
    endpoint = J('history/source_preparation/endpoint_plan.json')
    check(source_inv['source_sha256'] == source_peer['source_sha256'] == endpoint['source_sha256'] == SOURCE, 'source_headers', 'actual mathematical schema source')
    check(source_peer['status'] == 'PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API', 'source_headers', 'independent current source verdict')
    check(source_peer['source_commit'] == plan['compile_preparation_commit'], 'source_headers', 'current source review commit')
    check(source_peer['source_bytes'] == source_inv['source_bytes'] == 4137, 'source_headers', 'actual repaired source headers')
    check(source_peer['endpoints'] == plan['endpoints'], 'source_headers', 'qualified endpoint equality')
    check(endpoint['endpoints'][0]['qualified_name'] == plan['endpoints'][0], 'source_headers', 'endpoint object schema')
    check(H(RECORDS['history/source_preparation/import_inventory.json']) == source_peer['import_inventory_sha256'], 'source_headers', 'current source inventory pin')
    check(H(RECORDS['history/source_preparation/endpoint_plan.json']) == source_peer['endpoint_plan_sha256'], 'source_headers', 'full statement pin')

    old_rows = {row['path']:row for row in old_inp['protected_files']}
    rows = {row['path']:row for row in inp['protected_files']}
    old_dest = {row['path']:row for row in old_req['destinations']}
    dest = {row['path']:row for row in reqs['destinations']}
    check(len(old_rows) == len(old_dest) == 2807 and len(rows) == len(dest) == 2849, 'restoration', 'exact path counts')
    check(len(reqs['contents']) == reqs['distinct_payloads'] == 1600 and len(old_req['contents']) == 1582, 'restoration', 'exact locator counts')
    check(len(rows) == len(inp['protected_files']) and len(dest) == len(reqs['destinations']), 'restoration', 'unique input and destination paths')
    for path,row in old_rows.items():
        check(rows[path] == row, 'old_protections', path)
        check(dest[path] == old_dest[path], 'old_destinations', path)
    for key,value in old_req['contents'].items():
        check(reqs['contents'][key] == value, 'old_locators', key)
    for path,row in rows.items():
        d = dest[path]
        check(all(d[k] == row[k] for k in ('path','sha256','bytes')), 'restoration', path + ' input equality')
        check(d['content_key'] == row['sha256'], 'restoration', path + ' content key')
        content = reqs['contents'][d['content_key']]
        check(content['sha256'] == row['sha256'] and content['bytes'] == row['bytes'], 'restoration', path + ' content descriptor')
        check(type(row['bytes']) is int and row['bytes'] >= 0 and path.startswith(ROOT + '/'), 'restoration', path + ' bounded logical path')
    check(reqs['runtime'] == old_req['runtime'] and reqs['artifacts'] == old_req['artifacts'], 'runtime', 'unchanged original transport descriptors')
    check(reqs['new_runtime_destination'] != old_req['new_runtime_destination'], 'runtime', 'fresh distinct runtime destination')
    check(reqs['new_target_source_in_inputs'] is reqs['new_target_object_in_inputs'] is False, 'runtime', 'no new source/object preinstalled')
    check(reqs['current_remote_runtime_availability_asserted'] is False, 'runtime', 'no availability claim')

    preserved = plan['preserved_failed_compile_files']
    failure = J('_retained/original_failure_receipt.json')
    custody = J('_retained/original_failure_manifest.json')
    by_role = {row['role']:row for row in preserved}
    check(len(by_role) == len(preserved) == 23 and len(custody['exact_original_bodies']) == 19, 'failed_custody', '23 descriptors and 19 original bodies')
    expected_failure = {p:r['sha256'] for p,r in old_rows.items()}
    target = ROOT + '/anchored_successor_normalization/native/lean/' + MODULE.replace('.','/') + '.lean'
    check(target not in rows and target[:-5]+'.olean' not in rows, 'failed_custody', 'failed target excluded from new imported map')
    expected_failure[target] = OLD_SOURCE
    check(failure['protected_inputs_before'] == failure['protected_inputs_after'] == expected_failure and len(expected_failure) == 2808, 'failed_custody', 'exact original 2808 before/after keys')
    check(failure['status'] == 'COMPILER_ERROR' and failure['returncode'] == 1 and failure['source_sha256'] == OLD_SOURCE, 'failed_custody', 'original failure preserved')
    check('object_sha256' not in failure and 'object_bytes' not in failure, 'failed_custody', 'no original accepted target object')
    check(custody['original_intake_closed'] and custody['original_bodies_never_reserialized'], 'failed_custody', 'closed exact original custody')
    for row in custody['exact_original_bodies']:
        current = by_role[row['role']]
        check(all(current[k] == row[k] for k in ('git_blob','sha256','bytes')), 'failed_custody', row['role'] + ' original identity')
        check(current['path'] == 'prior_failed_compile/' + row['repository_path'].split('/original_first_compile_failure_51866189308/')[1], 'failed_custody', row['role'] + ' exact original alias')
    for row in preserved:
        check(all(files[row['path']][k] == row[k] for k in ('git_blob','sha256','bytes')), 'failed_custody', row['role'] + ' published alias')
        check(rows[row['workspace_path']]['sha256'] == row['sha256'] and rows[row['workspace_path']]['bytes'] == row['bytes'], 'failed_custody', row['role'] + ' restored protection')
    ready = by_role['canonical_original_runtime_READY']
    check(ready['workspace_path'] == ROOT+'/profile_compact_native_witness/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json', 'runtime', 'original READY preserved in original location')
    binding = J('dependency_binding.json')
    extra = {row['workspace_path']:row['sha256'] for row in preserved}
    for group, roles in binding['groups'].items():
        for role,desc in roles.items():
            suffix = '.json' if role in ('primary','official','invocation','compile','independent_review') else '.lean.txt' if role == 'audit_query' else '.log'
            path = ROOT+'/profile_compact_native_witness/compile_repair_0001/actual_dependency_evidence/'+group+'/'+role+suffix
            check(files[desc['path']]['sha256'] == desc['sha256'] and files[desc['path']]['bytes'] == desc['bytes'], 'new_evidence', group + '/' + role + ' scoped exact descriptor')
            extra[path] = desc['sha256']
    extra[ROOT+'/profile_compact_native_witness/compile_repair_0001/source_api_review.json'] = H(RECORDS['_retained/source_api_review.json'])
    check(len(extra) == 42 and set(extra) == set(rows)-set(old_rows), 'new_evidence', 'exact 23+18+1 additions')
    for path,pin in extra.items():
        check(rows[path]['sha256'] == pin, 'new_evidence', path)

    modules = {row['module']:row for row in inv['modules']}
    reviewed = {row['module']:row for row in source_inv['modules']}
    check(len(modules) == len(inv['modules']) == len(reviewed) == 90, 'closure', 'exact unique ninety imported modules')
    for name,row in modules.items():
        check(row['source_sha256'] == reviewed[name]['source_sha256'] and row['object_sha256'] == reviewed[name]['object_sha256'], 'closure', name + ' actual reviewed pair')
        for kind in ('source','object'):
            path = row[kind] if row[kind].startswith('/') else ROOT + '/' + row[kind]
            check(rows[path]['sha256'] == row[kind+'_sha256'] and rows[path]['bytes'] == row[kind+'_bytes'], 'closure', name + ' '+kind+' protected')
        for dependency in row['direct_p196_imports']:
            check(dependency in modules, 'closure', name+' -> '+dependency)
    target_imports = re.findall(r'^import (P196\S+)', RECORDS['_retained/repaired_source.lean.txt'], re.M)
    check(target_imports == inv['direct_imports'] == inv['direct_p196_imports'] == source_inv['direct_imports'], 'closure', 'exact actual target imports')
    seen=set(); todo=list(target_imports)
    while todo:
        name=todo.pop()
        if name in seen: continue
        seen.add(name); todo.extend(modules[name]['direct_p196_imports'])
    check(seen == set(modules) and MODULE not in modules, 'closure', 'exact transitive closure without extra modules')
    check(inv['accepted_dependency_modules'] == 90 and inv['prospective_total_module_closure'] == 91, 'closure', 'ninety imports and target closure ninety-one')
    contract = J('compile_source/first_compile_contract.json')
    for row in plan['compile_source_files']:
        check(files['compile_source/'+row['path']]['sha256'] == row['sha256'] and files['compile_source/'+row['path']]['bytes'] == row['bytes'], 'named_pins', 'compile source ' + row['path'])
    check(len(plan['compile_source_files']) == 7, 'gates', 'seven exact materialized source files')
    check(plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592 and plan['hosted_target_compile_limit'] == 1 and plan['official_replays'] == 0, 'gates', 'one strict compile with unchanged limits')
    check(plan['compiler_command'] == ['python3','-B','profile_compact_native_witness/compile_repair_0001/harness/compile_new_module.py',MODULE,'--group','ProfileCompactNativeWitness','--seconds','60','--stack-kib','262144'], 'gates', 'exact one-target compiler command')
    check("'FIRST_CHANGED_SOURCE_COMPILE_ONLY'" in coordinator and "'COMPILER_SUCCESS'" in coordinator and "'COMPILED_ONLY_OFFICIAL_PENDING'" in coordinator, 'gates', 'strict-only status contract')
    workflow=RECORDS['workflow.yml.draft']
    check('contents: read' in workflow and 'actions: read' in workflow and 'write' not in workflow, 'gates', 'read-only workflow permissions')
    check(workflow.count('run_first_compile.py') == 1 and 'cancel-in-progress: false' in workflow and 'timeout-minutes: 45' in workflow, 'gates', 'one coordinator and bounded noncancelling workflow')
    check(workflow.count('if: always()') == 2 and 'print_retained_diagnostics.py' in workflow and 'actions/upload-artifact@v4' in workflow, 'gates', 'bounded diagnostics and complete artifact always retained')
    check('profile_compact_native_witness/compile_repair_0001' in harness and 'p196_profile_compact_native_witness_compile_repair_0001_staging' in harness, 'gates', 'fresh repair stage and history paths')
    check(re.search(r'''["']-DwarningAsError=true["']''', harness) is not None and re.search(r'''["']-j1["']''', harness) is not None and 'RLIMIT_AS' in harness, 'gates', 'retained strict compiler flags and memory cap')
    check(manifest['actual_target_object'] is manifest['actual_compile_receipt'] is manifest['actual_run'] is manifest['actual_artifact'] is None, 'future_state', 'no fabricated execution identities')
    check(all(manifest[k] == 0 for k in ('subject_calls','compiler_calls','checker_calls','proof_calls','original_log_reads','archive_reads')), 'future_state', 'source-only zero calls')
    result = {'schema':'p196-native-witness-changed-source-independent-metadata-review-v1','status':'PASS','reviewed_commit':SUBJECT,'checks':sum(COUNTS.values()),'categories':dict(COUNTS),'subject_paths':395,'source_records_read':len(RECORDS),'raw_aliases_verified':alias_count,'exact_operations':44,'exact_substitutions':64,'unchanged_blocks':47,'original_input_paths':2807,'original_failed_map_entries':2808,'protected_paths':2849,'prospective_compile_protection_entries':2850,'payloads':1600,'accepted_dependencies':90,'target_closure':91,'subject_calls':0,'subject_AST_calls':0,'compiler_calls':0,'checker_calls':0,'proof_calls':0,'original_log_reads':0,'archive_reads':0,'activation_performed':False}
    (BASE/'independent_metadata_result.json').write_text(json.dumps(result,indent=2)+'\n')
    descriptors={name:{'sha256':H(raw),'git_blob':G(raw),'bytes':len(raw.encode())} for name,raw in RECORDS.items()}
    (BASE/'review_input_descriptors.json').write_text(json.dumps(descriptors,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result))

if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        incident={'status':'REVIEWER_VALIDATOR_STOPPED','error_class':type(error).__name__,'error':str(error),'checks_before_stop':sum(COUNTS.values()),'categories':dict(COUNTS),'subject_calls':0}
        index=len(list(BASE.glob('reviewer_failure_*.json')))+1
        (BASE/f'reviewer_failure_{index:04d}.json').write_text(json.dumps(incident,indent=2)+'\n')
        print(json.dumps(incident))
        raise
