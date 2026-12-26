#!/usr/bin/env python3
"""Independent, replayable text/data review of the R3 suffix15 local gate."""
import ast
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import sys

def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

def pin(value):
    raw = value.encode() if isinstance(value, str) else value
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def core(value):
    return {k: value[k] for k in ['bytes', 'sha256', 'git_blob']}

def functions(source):
    return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

def literal(source, name):
    for n in ast.parse(source).body:
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in n.targets):
            return ast.literal_eval(n.value)
    raise AssertionError('Missing literal: ' + name)

def ordered(rows):
    return {k: rows[k] for k in sorted(rows, key=lambda n: PurePosixPath(n).parts)}

def tree_pin(rows):
    root = {}
    for path, value in rows.items():
        parts = PurePosixPath(path).parts
        at = root
        for part in parts[:-1]:
            at = at.setdefault(part, {})
        at[parts[-1]] = value['git_blob']
    def visit(node):
        body = b''
        for name, value in sorted(node.items(), key=lambda item: (item[0] + ('/' if isinstance(item[1], dict) else '')).encode()):
            if isinstance(value, dict):
                mode, sha = '40000', visit(value)
            else:
                mode, sha = '100644', value
            body += mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(sha)
        return hashlib.sha1(b'tree ' + str(len(body)).encode() + b'\0' + body).hexdigest()
    return visit(root)

def review(data, input_pin):
    checks = []
    def check(name, condition, detail=None):
        if not condition:
            raise AssertionError(name + (': ' + str(detail) if detail is not None else ''))
        row = {'name': name, 'passed': True}
        if detail is not None:
            row['detail'] = detail
        checks.append(row)
    def raw(rows, path):
        return rows[path]['content']
    def document(rows, path):
        return json.loads(raw(rows, path))

    current, packet, old, history = (data[k] for k in ['current_payload', 'current_packet', 'baseline_payload', 'current_history'])
    assembly = data['assembly']
    delta = json.loads(assembly['CONTROLLER_DELTA.json'])
    handoff = json.loads(assembly['ROOT_NATIVE_HANDOFF.json'])
    control_raw = raw(packet, 'control.json')
    control = json.loads(control_raw)
    old_control_raw = assembly['original_control.json']
    old_control = json.loads(old_control_raw)
    manifest_raw = raw(current, 'payload_manifest.json')
    manifest = json.loads(manifest_raw)
    old_manifest = document(old, 'payload_manifest.json')
    binding = raw(current, 'frozen_input_binding.py')
    old_binding = raw(old, 'frozen_input_binding.py')
    driver = raw(current, 'actual_paired_gate.py')
    old_driver = raw(old, 'actual_paired_gate.py')
    plan = document(current, 'provenance/NEW20_FULL22_PLAN.json')
    old_plan = document(old, 'provenance/NEW20_FULL22_PLAN.json')
    prefix = document(current, 'provenance/ACCEPTED_LOCAL_PREFIX5.json')
    admission_raw = prefix['root_admission']['content']
    admission = json.loads(admission_raw)
    old_inventory = document(current, 'provenance/ACCEPTED_OLD57_INPUTS.json')
    source_report = json.loads(data['authorities']['source_review'])
    prior_gate = json.loads(data['authorities']['prior_gate_review'])
    prefix_review = json.loads(data['authorities']['prefix_review'])
    scope = {'new_modules':15, 'full_endpoints':17, 'new_native_stages':45,
             'old_modules':62, 'old_selected_files':129, 'old_native_stages':0, 'project_closure':77}
    check('input_schema', data['schema'] == 'p196-actual20-r3-independent-gate-inputs-v1')
    authorities = {
        'prior_gate_review': ('64248a8efa6f0302437bb67087f0c4af2b6b5d49',371052,'95364c902a2c614cfd41f7a946dfacd4a48e5315b61041631aae9a38992ca20d'),
        'source_review': ('be200787169b1c699e59621bbeedf9a90dd80552',1604315,'0c2662cea4343006ebc59de218f4efe4a3748494134aa7ed42bcf09e36552667'),
        'source_packet': ('56b4d9aff0a5a9f9543950fbbc8d939b0a51fa40',812886,'ee80964e9ea1c79354371e6ad1ffed3fa13c2c035dfe0da815f9f525b97c876e'),
        'prefix_review': ('88adee6fa2734d0d51063bc10dfb95d4584e69b6',586484,'4cde3c3671228b7abaa43ece948046bdde3f563b3a0f365a58d856ef3a982134'),
    }
    for name, (git, size, sha) in authorities.items():
        check('genuine_authority:' + name, pin(data['authorities'][name]) == {'bytes':size,'sha256':sha,'git_blob':git})
    check('genuine_root_prefix_admission', pin(admission_raw) == {'bytes':90485,'sha256':'cd23659cf13047c9ec6a025c3ebe819d578da2851dad8d892127275ba0429199','git_blob':'c0b64df5bc70ffe6b71574886aea09ec5d29011e'})
    for name, report, count in [('prior_gate',prior_gate,1889),('current_source',source_report,565),('original_prefix',prefix_review,1757)]:
        check('prior_executed_report:' + name, report['check_count'] == count == len(report['checks']) and all(r['passed'] is True for r in report['checks']))
    check('old_review_remains_authority_not_new_native', not prior_gate['native_acceptance'])
    check('current_source_four_and_seventeen', len(source_report['modules']) == 4 and source_report['site_count'] == 17 and not source_report['correction_required'])
    check('local_handoff_scope', handoff['scope'] == control['scope'] == manifest['scope'] == delta['scope'] == scope == literal(binding,'SCOPE'))
    check('local_handoff_not_execution', handoff['status'] == 'PREPARED_ONLY_NATIVE_NOT_EXECUTED' and handoff['native_processes'] == handoff['candidate_ref_actions'] == handoff['provider_original_requests'] == 0)
    check('honest_no_workflow_claim', handoff['source_commit'] is None and handoff['workflow_run'] is None and handoff['execution_owner'] == 'Root')
    check('original_attempt_preserved_and_new_absent', all(data['original_observation'].values()))
    check('exact_control_pin', pin(control_raw) == handoff['control'] == delta['current_control'] == {'bytes':1558345,'sha256':'e854179abc48a74ce3e5e709ce54cc48ef5044a629363fa75871c13891c0637f','git_blob':'6563ede83355b4555dff828b3d4e52deb742480d'})
    check('exact_manifest_pin', pin(manifest_raw) == handoff['manifest'] == delta['current_manifest'])
    check('all_control_copies_equal', control_raw == assembly['PREPARED_CONTROL.json'])
    check('original_control_exact_and_retained', pin(old_control_raw) == handoff['original_full20_context'] == delta['old_control'] == prefix['original_control'] and raw(history,'control.json') == old_control_raw)
    check('current_payload_membership', len(current) == 208 and set(current) == set(manifest['files']) | {'payload_manifest.json'})
    check('current_packet_membership', len(packet) == 226 and set(packet) == set(control['files']) | {'control.json'})
    for label, rows in [('payload',current),('packet',packet),('baseline',old),('retained_history',history)]:
        for path, item in rows.items():
            pure = PurePosixPath(path)
            check('safe_member:' + label + ':' + path, not pure.is_absolute() and '..' not in pure.parts and str(pure) == path)
            if 'content' in item:
                check('text_identity:' + label + ':' + path, pin(item['content']) == core(item))
            else:
                check('actual_binary_observation:' + label + ':' + path, item.get('actual_read_only_bytes_hashed') is True and item.get('body_omitted_from_text_replay') is True and pure.suffix in {'.olean','.trace'})
    for path, expected in manifest['files'].items():
        check('payload_manifest_body:' + path, core(current[path]) == core(expected))
    for path, expected in control['files'].items():
        check('prepared_control_body:' + path, core(packet[path]) == core(expected))
    check('payload_tree_identity', tree_pin(current) == '3e3f7c692616080fec558d0aeab20ac68bd707d3')
    py_names = sorted(p for p in current if p.endswith('.py'))
    check('same_nine_python_paths', len(py_names) == 9 and py_names == sorted(p for p in old if p.endswith('.py')))
    changed_python = [p for p in py_names if raw(current,p) != raw(old,p)]
    check('only_three_python_files_changed', changed_python == ['actual_paired_gate.py','frozen_input_binding.py','prepare_actual_paired.py'])
    recipes = delta['recipes']
    check('exact_recipe_cardinality', len(recipes) == 31 and {p:sum(r['file']==p for r in recipes) for p in changed_python} == {'actual_paired_gate.py':8,'frozen_input_binding.py':20,'prepare_actual_paired.py':3})
    for path in changed_python:
        forward = raw(old,path)
        for index, r in enumerate(recipes):
            if r['file'] != path:
                continue
            check('recipe_match:' + str(index), forward.count(r['before']) == r['count'])
            forward = forward.replace(r['before'],r['after'],r['count'])
        check('whole_forward:' + path, forward == raw(current,path))
        backward = raw(current,path)
        for index, r in reversed(list(enumerate(recipes))):
            if r['file'] != path:
                continue
            check('inverse_match:' + str(index), backward.count(r['after']) == r['count'])
            backward = backward.replace(r['after'],r['before'],r['count'])
        check('whole_inverse:' + path, backward == raw(old,path) == raw(history,path))
    for path in py_names:
        ast.parse(raw(current,path))
        old_f, new_f = functions(raw(old,path)), functions(raw(current,path))
        check('python_parse_and_function_set:' + path, set(new_f) == set(old_f) | ({'validate_local_prefix'} if path=='frozen_input_binding.py' else set()))
        changed_names = set()
        for name in old_f:
            if old_f[name] == new_f[name]:
                check('inherited_function:' + path + ':' + name, True)
            else:
                changed_names.add(name)
        allowed = {'actual_paired_gate.py':{'main'},'prepare_actual_paired.py':{'prepare'},
                   'frozen_input_binding.py':{'read_context','selected_files','validate_texts','required_payload_files','expected_copy_receipt','prepare_model'}}.get(path,set())
        check('bounded_changed_function_set:' + path, changed_names == allowed, sorted(changed_names))
    helper = raw(current,'successor_gate.py')
    check('whole_runtime_and_native_helpers_exact', all(raw(current,p)==raw(old,p) for p in ['successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','archive_inventory.py','save_job_outcomes.py','history/physical_four_gate.py']))
    start = driver.index('            records.append(h.run_stage("compile",')
    end = driver.index('            axioms =', start)
    native_block = driver[start:end]
    check('accepted_native_block_exact', pin(native_block) == prior_gate['native_block'] == delta['native_invocation_block'])
    check('accepted_run_stage_exact', pin(functions(helper)['run_stage'] + '\n') == prior_gate['run_stage'])
    local_markers = [
        'parser.add_mutually_exclusive_group(required=True)', 'mode.add_argument("--prepare-only", action="store_true")',
        'mode.add_argument("--execute-local", action="store_true")', 'if args.prepare_only:',
        'h.require(args.execute_local, "Explicit Root-owned local execution required")',
        '"execution_environment": "ROOT_OWNED_LOCAL"', '"source_commit": None', '"workflow_run": None',
        'h.require(not output.exists()', 'h.require(not obj.exists(), "New target object must be absent")',
        'for index, row in enumerate(rows):', 'h.require(h.NATIVE_PROCESSES == 45',
        '"FIFTEEN_MODULES_SEVENTEEN_ENDPOINTS_PASS"', '"uncompleted_modules": MODULES[len(accepted):]',
    ]
    for index, marker in enumerate(local_markers):
        check('execution_guard:' + str(index), marker in driver)
    check('prepare_only_returns_before_native', driver.index('if args.prepare_only:') < driver.index('h.require(args.execute_local') < driver.index('h.validate_runtime(args, control)') < driver.index('for index, row in enumerate(rows):'))
    check('no_expanded_proof_dispatch', driver.count('h.run_stage(')==3 and 'NATIVE_PROCESSES == 60' not in driver)
    check('first_five_only_data_context', not set(control['new_order']) & set(prefix['completed_order']))
    check('prefix_current_literal_and_pin', literal(binding,'PREFIX_MODULES') == prefix['modules'] and literal(binding,'PREFIX_PIN') == pin(raw(current,'provenance/ACCEPTED_LOCAL_PREFIX5.json')))
    check('root_and_peer_literal_pins', literal(binding,'ROOT_PREFIX_ADMISSION_PIN') == pin(admission_raw) and literal(binding,'PREFIX_REVIEW_PIN') == pin(data['authorities']['prefix_review']))
    check('prefix_peer_raw_is_exact', prefix['independent_original_review']['content'] == data['authorities']['prefix_review'])
    check('root_final_admission_status', admission['schema']=='p196-root-original-prefix5-acceptance-v1' and admission['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL5TYPE_AXIOM' and admission['authority']=='Root129')
    check('root_admission_counts_and_boundary', admission['accepted_module_count']==admission['accepted_full_endpoint_count']==5 and admission['accepted_original_stage_count']==15 and admission['original_native_process_count']==16 and admission['scope']['failed_sixth_excluded'] and admission['scope']['later14_unattempted'])
    check('distinct_root_replay_of_original_review', admission['root_actual_replay']['full_report_byte_exact'] is True and core(admission['independent_validation']['report']) == pin(data['authorities']['prefix_review']) and prefix_review['root_admission_granted_by_this_report'] is False)
    check('accepted_prefix_order_and_original_control', prefix['completed_order'] == old_control['new_order'][:5] and prefix['original_order']==old_control['new_order']==plan['new_order'] and prefix['remaining_order']==control['new_order']==old_control['new_order'][5:] and admission['original_control']==pin(old_control_raw))
    check('original_old57_whole_inventory_unchanged', raw(current,'provenance/ACCEPTED_OLD57_INPUTS.json')==raw(old,'provenance/ACCEPTED_OLD57_INPUTS.json'))
    check('old62_order_and_disjoint_scope', control['old_order']==old_control['old_order']+prefix['completed_order'] and len(set(control['old_order']))==62 and not set(control['old_order']) & set(control['new_order']))
    for path,item in prefix['files'].items():
        check('preserved_prefix_text:' + path, pin(item['content']) == core(item))
    original_result = json.loads(prefix['files']['result.json']['content'])
    check('original_failure_not_relabelled', original_result['status']=='FAILED' and original_result['native_processes']==16 and len(original_result['accepted_modules'])==5 and original_result['failed_module']==plan['new_order'][5])
    for index,module in enumerate(prefix['completed_order']):
        row = prefix['modules'][module]
        adm = admission['accepted_modules'][index]
        check('admitted_prefix_identity:' + module, adm['module']==module and all(core(adm[k])==row[k] for k in ['source','audit','object']) and adm['object']['remote_git_blob_created'] is True)
        for field,suffix in [('source','.lean'),('object','.olean')]:
            path = 'work/'+module.replace('.','/')+suffix
            check('actual_prefix_copy:' + module + ':' + field, core(current[path])==core(packet[path])==row[field])
        check('prefix_trace_selection_not_invented:' + module, row['selected_trace'] is None and 'work/'+module.replace('.','/')+'.trace' not in current)
        check('completed_source_and_audit_unchanged:' + module, row['source']['sha256']==old_control['modules'][index]['source_sha256'] and row['audit']['sha256']==old_control['modules'][index]['audit_sha256'])
        original_raw = prefix['files'][row['original_result_path']]['content']
        result = json.loads(original_raw)
        check('original_prefix_result:' + module, pin(original_raw)==row['original_result'] and result['control_sha256']==pin(old_control_raw)['sha256'] and result['native_processes']==3 and result['full_type_examples']==1)
        check('original_prefix_full_type:' + module, result['explicit_type_examples']==old_control['modules'][index]['type_examples'] and result['endpoints']==old_control['modules'][index]['endpoints'])
    current_source_map = literal(binding,'CURRENT_SOURCE_BINDINGS')
    check('source_authority_map_is_plan_and_origin', current_source_map==plan['source_revision']['source_bindings']==document(current,'provenance/BUNDLE_ORIGIN.json')['source_revision']['source_bindings'])
    changed_source_modules = {r['module']:r for r in source_report['modules']}
    check('exact_four_source_indices', sorted(r['original_index'] for r in changed_source_modules.values())==[5,7,9,17])
    expected_rows=[]
    for index, row in enumerate(plan['modules']):
        module=row['module'];stem=module.rsplit('.',1)[-1];base='targets/'+stem+'/'
        original=old_plan['modules'][index]
        source=raw(current,base+'source.lean.txt');audit=raw(current,base+'ImportedAudit.lean.txt');metadata=document(current,base+'ENDPOINTS.json')
        check('original_order_metadata:' + module, row['index']==index and module==old_control['new_order'][index] and metadata['module']==module)
        check('full_audit_and_metadata_unchanged:' + module, raw(current,base+'ImportedAudit.lean.txt')==raw(old,base+'ImportedAudit.lean.txt') and raw(current,base+'ENDPOINTS.json')==raw(old,base+'ENDPOINTS.json'))
        check('current_source_pin_and_owner:' + module, pin(source)==core(row['source'])==core(current_source_map[module]['current']) and row['selected_source_authority']=={'ref':row['source']['ref'],'path':row['source']['path']})
        check('unchanged_full_contract:' + module, row['endpoints']==original['endpoints']==metadata['endpoints'] and row['full_endpoint_count']==original['full_endpoint_count']==len(metadata['type_examples']))
        if module in changed_source_modules:
            reviewed=changed_source_modules[module]
            check('independently_reviewed_current_source:' + module, pin(source)==core(reviewed['source']) and pin(audit)==core(reviewed['audit']) and row['selected_source_authority']==reviewed['source_origin'])
            check('exact_old_changed_source_retention:' + module, raw(history,base+'source.lean.txt')==raw(old,base+'source.lean.txt'))
        else:
            check('sixteen_other_sources_whole_exact:' + module, source==raw(old,base+'source.lean.txt') and row==original)
        if index>=5:
            prior=copy.deepcopy(old_control['modules'][index])
            prior.update(index=index-5,original_index=index,
                         source_sha256=row['source']['sha256'],source_bytes=row['source']['bytes'],source_git_blob=row['source']['git_blob'],
                         source_origin=row['selected_source_authority'],canonical_source=row['source'])
            expected_rows.append(prior)
            check('new_suffix_no_existing_object:' + module, 'work/'+module.replace('.','/')+'.olean' not in packet)
    check('exact_suffix_rows_full_types_and_renumbering', control['modules']==expected_rows and sum(r['full_endpoint_count'] for r in expected_rows)==17)
    available=set(control['old_order'])
    for row in expected_rows:
        check('suffix_dependency_precedes:' + row['module'], {n for n in row['imports'] if n.startswith('P196.')} <= available)
        available.add(row['module'])
    check('unchanged_full_restoration_closure', len(available)==77 and available==set(old_control['old_order'])|set(old_control['new_order']))
    old_selected={}
    for module in old_inventory['old_order']:
        row=old_inventory['modules'][module]
        for field,suffix in [('source','.lean'),('object','.olean')]:
            old_selected['work/'+module.replace('.','/')+suffix]=core(row[field])
        if row['selected_trace'] is not None:
            old_selected['work/'+module.replace('.','/')+'.trace']=core(row['selected_trace'])
    check('original119_selection',len(old_selected)==119 and sum(p.endswith('.trace') for p in old_selected)==5)
    for name,value in old_selected.items():
        check('unchanged_original_old_file:'+name,core(current[name])==core(old[name])==value)
    selected=dict(old_selected)
    for module,row in prefix['modules'].items():
        selected['work/'+module.replace('.','/')+'.lean']=row['source']
        selected['work/'+module.replace('.','/')+'.olean']=row['object']
    selected=ordered(selected)
    expected_receipt={'schema':'p196-actual20-old62-copy-receipt-v1','status':'ACTUAL_SELECTED_BYTES_MATCH_ROOT_ACCEPTED_INPUTS',
        'authority_commit':old_control['canonical_commit'],'root_accepted_inventory':old_control['accepted_inputs'],
        'modules':control['old_order'],'files':selected,'accepted_prefix5':pin(raw(current,'provenance/ACCEPTED_LOCAL_PREFIX5.json')),
        'root_prefix_admission':pin(admission_raw),'selected_files':129,'selected_traces':5,
        'trace_policy':old_inventory['trace_policy'],'old_compilations':0,'old_replays':0,'old_audits':0,'new_admission_by_copy_adapter':False}
    receipt_raw=raw(packet,'evidence/OLD62_COPY_RECEIPT.json')
    check('independent_actual_copy_receipt',encode(expected_receipt)==receipt_raw.encode())
    dependencies=copy.deepcopy(old_control['dependencies'])
    for module,row in prefix['modules'].items():
        dependencies[module]={'source_sha256':row['source']['sha256'],'object_sha256':row['object']['sha256'],
            'source':row['source'],'object':row['object'],'original_record_in':'provenance/ACCEPTED_LOCAL_PREFIX5.json',
            'original_record_key':module,'root_admission':pin(admission_raw),'original_result':row['original_result']}
    check('old57_dependencies_unchanged_plus_exact_five',control['dependencies']==dependencies and len(dependencies)==62)
    validation={
        'schema':'p196-actual20-frozen-input-validation-v1','status':'PASS_SOURCE_AND_DESCRIPTOR_DATA_ONLY',
        'canonical_commit':old_control['canonical_commit'],'plan':pin(raw(current,'provenance/NEW20_FULL22_PLAN.json')),
        'accepted_inventory':old_control['accepted_inputs'],'root_input_checks':old_control['root_input_checks'],
        'current_accepted_api_bindings':old_control['current_accepted_api_bindings'],'scope':scope,
        'new_order':control['new_order'],'old_order':control['old_order'],
        'full_endpoints':[n for r in expected_rows for n in r['endpoints']],
        'source_policy_checked_new_modules':15,'full_audits_exact':20,'old_source_bodies_checked':62,
        'selected_trace_policy':old_inventory['trace_policy'],'native_processes':0,
        'old_binary_body_validation':'Performed separately by actual_copy_receipt; descriptors alone do not validate objects',
        'original_full20_new_order':old_control['new_order'],
        'original_full22_endpoints':[n for r in old_control['modules'] for n in r['endpoints']],
        'accepted_local_prefix5':pin(raw(current,'provenance/ACCEPTED_LOCAL_PREFIX5.json')),
        'root_prefix_admission':pin(admission_raw),'original_source_context_checked':20,
    }
    validation_raw=raw(packet,'evidence/FROZEN_INPUT_VALIDATION.json')
    check('independent_full_context_validation',encode(validation)==validation_raw.encode())
    generated={'evidence/FROZEN_INPUT_VALIDATION.json':encode(validation),
               'evidence/OLD62_COPY_RECEIPT.json':encode(expected_receipt),'payload_manifest.json':manifest_raw.encode()}
    files={name:core(item) for name,item in manifest['files'].items()}
    for name,value in generated.items():
        check('generated_name_not_payload_collision:'+name,name not in files)
        files[name]=pin(value)
    for row in expected_rows:
        check('new_source_path_not_old_collision:'+row['module'],row['source_path'] not in files)
        files[row['source_path']]={'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}
    expected_control={
        'schema':'p196-actual20-suffix15-full17-control-v1','branch':literal(binding,'BRANCH'),
        'canonical_commit':old_control['canonical_commit'],'canonical_directory':old_control['canonical_directory'],
        'scope':scope,'source_plan':pin(raw(current,'provenance/NEW20_FULL22_PLAN.json')),
        'accepted_inputs':old_control['accepted_inputs'],'accepted_local_prefix5':pin(raw(current,'provenance/ACCEPTED_LOCAL_PREFIX5.json')),
        'root_prefix_admission':pin(admission_raw),'root_input_checks':old_control['root_input_checks'],
        'current_accepted_api_bindings':old_control['current_accepted_api_bindings'],'payload_manifest':pin(manifest_raw),
        'files':ordered(files),'modules':expected_rows,'new_order':old_control['new_order'][5:],
        'old_order':old_control['old_order']+old_control['new_order'][:5],'dependencies':dependencies,
        'dependency_compilations':0,'dependency_replays':0,'dependency_audits':0,
        'runtime':old_control['runtime'],'toolchain':old_control['toolchain'],'checker_commit':old_control['checker_commit'],
        'limits':old_control['limits'],'original_intake':old_control['original_intake'],
        'scope_note':'Compile/replay/full-audit only the remaining fifteen original targets. Copy original old57 plus Root-admitted first5: old62/129 files, native0. Preserve original20/full22 context. No whole196 claim.',
    }
    check('independent_complete_prepared_control',encode(expected_control)==control_raw.encode())
    check('unchanged_runtime_limits_policy',control['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'jobs':1} and control['runtime']==old_control['runtime'] and control['toolchain']==old_control['toolchain'] and control['checker_commit']==old_control['checker_commit'])
    expected_runtime={'compiler':control['runtime']['lean_sha256'],'checker':control['runtime']['checker_sha256'],
                      'export_receipt':control['runtime']['export_receipt_sha256'],'runtime_manifest':control['runtime']['manifest_sha256']}
    for name,sha in expected_runtime.items():
        observed=data['runtime_actual_readbacks'][name]
        check('actual_runtime_read_only_pin:'+name,observed['sha256']==sha and observed['executed'] is False)
    command=handoff['command']
    base='/workspace/scratch/ab208c869d0b/research_cache/actual20_r3_local/build_v1'
    check('exact_root_command',command==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3',base+'/packet/actual_paired_gate.py','--packet',base+'/packet','--expected-control',pin(control_raw)['sha256'],'--output',base+'/native-attempt-1','--execute-local'])
    prep=json.loads(assembly['PREPARATION_RECEIPT.json']);preflight=json.loads(assembly['preflight_result.json'])
    check('actual_author_prepare_only_evidence',prep['native_processes']==0 and prep['actual_selected_old_files_hashed_and_copied']==129 and prep['control']==pin(control_raw) and preflight['native_processes']==0 and preflight['accepted_modules']==[] and preflight['new_acceptance'] is False)
    production=data['production_data_execution']
    check('independent_actual_production_data_run',production['operations']==['validate_payload','read_context','validate_texts','actual_copy_receipt','prepare_model'] and production['control']==pin(control_raw) and production['rows']==15 and production['full_endpoints']==17 and production['selected_actual_files']==129)
    check('independent_actual_production_control_and_receipts',production['byte_exact_control'] and production['byte_exact_generated'] and production['generated']=={k:pin(v) for k,v in generated.items()})
    check('data_execution_cannot_run_native_or_network',production['all_process_and_network_calls_blocked'] and not production['native_driver_main_imported_or_executed'] and not production['runtime_executables_run'] and production['provider_original_requests']==0 and production['native_counters'] and all(n==0 for n in production['native_counters'].values()))
    for rejection in production['rejections']:
        check('actual_prefix_rejection:'+rejection['name'],rejection['rejected'] is True and rejection['exception']=='ValueError',rejection['message'])
    author=json.loads(assembly['LOCAL_PREPARATION_REPORT.json'])
    check('author_report_scope_and_no_native',author['check_count']==411==len(author['checks']) and all(r['passed'] for r in author['checks']) and author['native_processes']==0 and author['scope']==scope)
    findings=[
        'This is an independent bounded controller/data review; prior R2 gate1889, current source565 and original-prefix1757 remain separate authorities.',
        'The Root c0b64 approval is distinct, genuine and byte-bound. Its original failed20 aggregate remains FAILED; only first5/full5/15 stages were admitted.',
        'The source loop is projected from original indices5..19 into current indices0..14; all full17 endpoint type bodies remain literal original audits.',
        'All first5 sources and objects are copied into old62. No first5, old57 or accepted supplier is scheduled for compilation, replay or audit.',
        'The original119 selection remains byte-identical. Ten actual prefix source/object files raise it to129; exactly the original five traces are selected.',
        'All129 old selected files were read and hashed locally without execution. Text replay uses these recorded observations and does not claim a fresh binary read.',
        'Root-approved source packet56b4 and source reviewbe200 bind exactly four remaining sources and17 typed if_pos spans; other16 original source bodies and all22 audits remain unchanged.',
        'All31 forward/inverse recipes reproduce the exact three changed Python files; six other Python files are whole-byte identical.',
        'The new prefix validator binds complete original records, logs, same-object stages and Root authority; three independent in-memory mutations were rejected.',
        'The 686-byte native command block and2118-byte run_stage are exactly the independently reviewed R2 bytes.',
        'The explicit mutually exclusive --prepare-only / --execute-local gate remains. No implicit hosted identity or workflow run is claimed.',
        'Runtime36 compiler/checker bytes and receipt/manifest were read and matched, never executed. Limits stay8GiB,1200cpu/1200wall seconds and one thread.',
        'The driver creates a fresh attempt directory only, snapshots all old/new inputs and preserves a separately completed successful prefix on failure.',
        'The independent data execution called only validated binding functions, with process/network audit-hook denial, and reconstructed the complete1558345-byte control exactly.',
        'The independently written semantic/control reconstruction also matches every prepared byte, including component-wise file ordering.',
        'Current payload contains208 files; prepared packet contains225 listed members plus control.json. Review files remain outside strict payload.',
        'The inherited driver docstring still describes the original20/old57 historical cohort; executable scope, command, rows and results explicitly enforce15/62.',
        'No native acceptance, new original acquisition, ref action or candidate publication is granted by this report. Root owns the exact command and original custody.',
        'Three reviewer-harness assumptions were corrected transparently: observe returned module objects rather than an empty sys.modules registry; name the actual prepare function; retain the accepted run_stage trailing newline. All prior attempts are preserved, with no payload or original changes.',
        'The pending native-attempt-1 directory remained absent before and after review. This verdict is preparation-only until Root executes once.',
    ]
    return {
        'schema':'p196-actual20-r3-suffix15-independent-controller-review-v1',
        'status':'PASS_LOCAL_SUFFIX15_CONTROLLER_DATA_REVIEW_ROOT_EXECUTION_PENDING',
        'reviewer':'verification_route','controller_author':'support_witness_lean',
        'correction_required':False,'native_acceptance':False,'input':input_pin,
        'scope':scope,'handoff':handoff,'control':pin(control_raw),'manifest':pin(manifest_raw),
        'payload_tree':tree_pin(current),'prior_gate_review':pin(data['authorities']['prior_gate_review']),
        'source_review':pin(data['authorities']['source_review']),'root_prefix_admission':pin(admission_raw),
        'original_prefix_review':pin(data['authorities']['prefix_review']),
        'source_owner':source_report['source_owner'],'current_order':control['new_order'],'old_order':control['old_order'],
        'source_changes':[{'module':m,'source':r['source'],'audit':r['audit'],'original_index':r['original_index']} for m,r in changed_source_modules.items()],
        'recipe_count':len(recipes),'native_block':pin(native_block),'run_stage':pin(functions(helper)['run_stage'] + '\n'),
        'runtime_actual_readbacks':{k:{n:v for n,v in row.items() if n!='content'} for k,row in data['runtime_actual_readbacks'].items()},'selected_old_file_observations':selected,
        'production_data_execution':production,'reviewer_harness_history':{'directory':'history','record':'HISTORY.json','preserved_attempts':['collector_registry_observer_attempt1.py','checker_prepare_name_attempt1.py','checker_span_newline_attempt2.py'],'payload_or_original_changes':0},
        'check_count':len(checks),'checks':checks,'rejection_count':len(production['rejections']),
        'finding_count':len(findings),'findings':findings,
        'execution':{'kind':'Python text/AST/data only; recorded read-only binary observations',
                     'native_processes':0,'provider_original_requests':0,'candidate_or_ref_actions':0,'new_acceptance':False},
    }

if __name__ == '__main__':
    if len(sys.argv)!=3:
        raise SystemExit('usage: review_gate.py INPUTS.json REVIEW.json')
    source=Path(sys.argv[1]).read_bytes()
    result=review(json.loads(source),pin(source))
    raw=encode(result)
    Path(sys.argv[2]).write_bytes(raw)
    print(json.dumps({'status':result['status'],'checks':result['check_count'],'rejections':result['rejection_count'],
                      'findings':result['finding_count'],'report':pin(raw)}))
