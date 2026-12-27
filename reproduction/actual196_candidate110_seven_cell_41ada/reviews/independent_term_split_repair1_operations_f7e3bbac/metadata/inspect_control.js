function inspectRepair1CurrentControls(input) {
 const F=input.files,V=p=>F[p].value,R=p=>F[p].raw,records=[];
 const canonical=v=>JSON.stringify(v===null||typeof v!=='object'?v:Array.isArray(v)?v.map(x=>JSON.parse(canonical(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canonical(v[k]))])));
 const check=(id,actual,expected)=>{const pass=canonical(actual)===canonical(expected);records.push({id,pass,actual,expected});return pass;};
 const has=(id,path,text)=>check(id,{present:R(path).includes(text),text},{present:true,text});
 const p=V('plan.json'),c=V('compile_source/first_compile_contract.json'),idx=V('checkout_payload_index.json'),request=V('review_request.json'),dr=V('decoder/review_request.json'),contract=V('decoder/new_source_contract.json'),intake=V('original_intake_binding_contract.json'),projection=V('decoder/role_projection.json'),exports=V('stdout_export_contract.json');
 const coordinator='run_first_compile.py',restorer='restore_inputs.py',installer='install_new_source.py',harness='compile_source/harness/compile_new_module.py',guard='require_actual_dependencies.py',producer='print_retained_diagnostics.py',decoder='decoder/decode_owned_original.js',workflow='workflow.yml.draft';
 const snippets=[
 ['coordinator/current_plan',coordinator,"PLAN_SHA = '"+F['plan.json'].pin.sha256+"'"],
 ['coordinator/current_protections',coordinator,"PROTECTED_COUNT = int('44')"],
 ['coordinator/current_status',coordinator,"plan['status'] == '"+p.status+"'"],
 ['coordinator/current_endpoint_order',coordinator,"plan['endpoints'] == ["+p.endpoints.map(x=>"'"+x+"'").join(',')+"]"],
 ['coordinator/current_imports',coordinator,"plan['accepted_dependencies'] == 13"],
 ['coordinator/current_closure',coordinator,"plan['protected_paths'] == PROTECTED_COUNT and plan['target_closure'] == 14"],
 ['coordinator/current_parent_inventory',coordinator,"parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 5"],
 ['coordinator/source_snapshot_size',coordinator,"checked(stage / 'source.lean.snapshot', plan['source_sha256'], 4184)"],
 ['coordinator/installed_source_size',coordinator,"checked(TARGET, plan['source_sha256'], 4184)"],
 ['coordinator/dispatch_single_parent',coordinator,"[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]"],
 ['coordinator/actual_attempt_one',coordinator,"env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1'"],
 ['coordinator/future_branch',coordinator,"env.get('GITHUB_REF') == 'refs/heads/' + plan['branch']"],
 ['coordinator/future_workflow',coordinator,"env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +"],
 ['coordinator/current_peer_status',coordinator,"review['status'] == plan['required_review_status']"],
 ['coordinator/current_compile_status',coordinator,"review['compile_status'] == plan['required_compile_review_status']"],
 ['coordinator/current_decoder_status',coordinator,"review['decoder_status'] == plan['required_decoder_review_status']"],
 ['coordinator/current_decoder_producer',coordinator,"review['producer_sha256'] == plan['producer_sha256'] and\n         review['decoder_sha256'] == plan['decoder_sha256']"],
 ['coordinator/typed_peer_counts',coordinator,"type(review['accepted_dependencies']) is int and review['accepted_dependencies'] == 13"],
 ['coordinator/typed_peer_endpoints',coordinator,"type(review['endpoint_count']) is int and review['endpoint_count'] == 3 and review['endpoints'] == plan['endpoints']"],
 ['coordinator/dispatch_all_digests',coordinator,"need(review[key] == value and dispatch[key] == value, 'Exact reviewed dispatch field: ' + key)"],
 ['coordinator/direct_import',coordinator,"['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'], 'Exact new direct import'"],
 ['coordinator/first_compile_only',coordinator,"plan['hosted_target_compile_limit'] == 1 and plan['official_replays'] == 0"],
 ['coordinator/compile_seconds_memory',coordinator,"plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592"],
 ['coordinator/no_prior_runtime_roots',coordinator,"not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists()"],
 ['coordinator/one_execution_evidence',coordinator,"need(not evidence.exists(), 'Never repeat the original hosted execution')"],
 ['coordinator/precompile_freshness',coordinator,"old_snapshot(inputs) == old and not TARGET.with_suffix('.olean').exists() and\n         not (D / 'compile_history').exists() and not STAGING.exists()"],
 ['coordinator/compile_command',coordinator,"'python3', '-B', 'candidate110_seven_cell/term_split_repair1_compile/harness/compile_new_module.py', MODULE,\n        '--group', GROUP, '--seconds', '60', '--stack-kib', '262144'"],
 ['coordinator/strict_receipt_command',coordinator,"[str(LEAN), '-j1', '-s262144', '-DwarningAsError=true', '-o',"],
 ['coordinator/strict_receipt_scope',coordinator,"cr['virtual_memory_limit_bytes'] == 8589934592 and cr['official_replay'] is False and\n         cr['old_import_build'] is False"],
 ['coordinator/protections_before_after',coordinator,"cr['protected_inputs_before'] == cr['protected_inputs_after']"],
 ['coordinator/exact_protected_union',coordinator,"normalized == expected_normal and\n         all(cr['protected_inputs_before'].get(name) == pin for name, pin in old.items())"],
 ['coordinator/installed_helpers_receipt',coordinator,"installation['status'] == 'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL'"],
 ['coordinator/dependency_receipt_status',coordinator,"dependency_readback['status'] == 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'"],
 ['coordinator/dependency_receipt_counts',coordinator,"dependency_readback['accepted_dependency_modules'] == 13 and\n         dependency_readback['complete_target_closure'] == 14"],
 ['coordinator/restoration_receipt_status',coordinator,"restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'"],
 ['coordinator/compiled_only_report',coordinator,"'status': 'COMPILED_ONLY_OFFICIAL_PENDING'"],
 ['coordinator/report_imports',coordinator,"'accepted_dependencies': 13, 'complete_closure': new_closure"],
 ['coordinator/report_official_pending',coordinator,"'official_replays': 0, 'fresh_imported_axiom_audits': 0, 'full_kernel_acceptance': False"],
 ['restorer/requirements_pin',restorer,"REQUIREMENTS_SHA = '"+F['requirements.json'].pin.sha256+"'"],
 ['restorer/index_pin',restorer,"CHECKOUT_INDEX_SHA = '"+F['checkout_payload_index.json'].pin.sha256+"'"],
 ['restorer/index_size',restorer,"CHECKOUT_INDEX_BYTES = "+F['checkout_payload_index.json'].pin.bytes],
 ['restorer/tree_pin',restorer,"CHECKOUT_TREE = '"+p.checkout_payload_tree+"'"],
 ['restorer/origin_pin',restorer,"ORIGINAL_REQUIREMENTS_SHA = '"+F['requirements.json'].pin.sha256+"'"],
 ['restorer/index_count',restorer,"type(index['entries']) is list and len(index['entries']) == 28"],
 ['restorer/actual_count',restorer,"len(actual) == index['entry_count'] == 28"],
 ['restorer/actual_total',restorer,"sum(row['bytes'] for row in actual.values()) == index['total_payload_bytes'] == 1278999"],
 ['restorer/actual_maximum',restorer,"max(row['bytes'] for row in actual.values()) == index['maximum_payload_bytes'] == 800836"],
 ['restorer/current_count_gate',restorer,"len(rows) == len({x['path'] for x in rows}) == int('44') and len(contents) == int('43')"],
 ['restorer/main_count_gate',restorer,"requirements['required_paths'] == int('44')"],
 ['restorer/current_status_gate',restorer,"requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"],
 ['restorer/receipt_imports',restorer,"'requirements_sha256': REQUIREMENTS_SHA, 'source_object_import_pairs': 13"],
 ['restorer/one_copy_no_network',restorer,"'maximum_attempts': 1,\n            'http_requests': 0,\n            'network_fallback': False"],
 ['restorer/current_original_identity',restorer,"git_h.hexdigest() == row['blob']"],
 ['installer/contract_pin',installer,"hashlib.sha256(contract_raw).hexdigest()=='"+F['compile_source/first_compile_contract.json'].pin.sha256+"'"],
 ['installer/current_status',installer,"contract['status']=='"+c.status+"'"],
 ['installer/current_source_commit',installer,"contract['source_boundary_commit']=='"+p.compile_preparation_commit+"'"],
 ['installer/current_source_status',installer,"contract['source_review_status']=='PASS_SEVENCELL_TERM_SPLIT_REPAIR_SOURCE_API'"],
 ['installer/current_source_pin',installer,"contract['source_sha256']=='"+p.source_sha256+"'"],
 ['installer/current_protection_count',installer,"type(contract['protected_paths']) is int and contract['protected_paths']==44"],
 ['installer/no_target_or_object',installer,"not target.exists() and not target.with_suffix('.olean').exists()"],
 ['installer/current_review_alias',installer,"if dst==D/'source_api_review.json':\n  assert dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw"],
 ['harness/current_input_pin',harness,'if sha(extra_path)!="'+F['compile_source/harness/execution_inputs.json'].pin.sha256+'"'],
 ['harness/current_accepted_receipt',harness,'if sha(rp)!="'+F['accepted_imports.json'].pin.sha256+'"'],
 ['harness/current_import_scope',harness,'extra["dependency_count"]!=13 or extra["complete_closure_count"]!=14'],
 ['harness/current_protections',harness,'if len(rows)!=44 or len({row["path"] for row in rows})!=44'],
 ['harness/current_source_binding',harness,'if sha(target)!=extra["source_sha256"]'],
 ['harness/strict_threads_and_warnings',harness,'cmd=[str(LEAN),"-j1",f"-s{args.stack_kib}","-DwarningAsError=true","-o",str(output),str(src)]'],
 ['harness/memory_limit',harness,'resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))'],
 ['harness/no_successful_recompile',harness,'raise RuntimeError("reuse successful object")'],
 ['guard/current_source_size',guard,"binding['source_bytes'] == plan['source_bytes'] == 4184"],
 ['guard/current_API_status',guard,"'PASS_SEVENCELL_TERM_SPLIT_REPAIR_SOURCE_API'"],
 ['guard/current_Root_schema_consumption',guard,"root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256']"],
 ['guard/current_Root_freshness',guard,"root_review['actual_object'] is None and root_review['source_compiler_calls'] == 0"],
 ['guard/closed_failed_source',guard,"failure['status'] == 'VERIFIED_COMPILER_ERROR_UNAVAILABLE_BY_CONTRA_TACTIC'"],
 ['guard/closed_failed_counters',guard,"failure['original_requests'] == failure['decoder_invocations'] == 1"],
 ['guard/prior_protection_preservation',guard,"requirements['destinations'][:35] == previous['destinations']"],
 ['guard/material_repair_byte_gate',guard,"old_text.replace(operation['old'], operation['new']) == current_text"],
 ['guard/current_restoration_gate',guard,"requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 44"],
 ['guard/current_payload_gate',guard,"requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 43"],
 ['guard/current_checkout_count',guard,"len(git_rows) == 28 and len(index['entries']) == 28"],
 ['guard/current_returned_status',guard,"'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'"],
 ['guard/current_returned_counts',guard,"'accepted_dependency_modules': 13, 'complete_target_closure': 14,\n            'protected_paths': 44"],
 ['workflow/current_branch',workflow,'branches: ['+p.branch+']'],
 ['workflow/current_package',workflow,'PACKAGE: '+p.package],
 ['workflow/future_single_coordinator',workflow,'python3 -B -E "$PACKAGE/run_first_compile.py" --package "$PACKAGE"'],
 ['workflow/future_bounded_producer',workflow,'python3 -B -E "$PACKAGE/print_retained_diagnostics.py" --package "$PACKAGE"'],
 ['workflow/originals_always_preserved',workflow,'retention-days: 30'],
 ['workflow/assertions_enabled',workflow,'python3 -B -E ']
 ];
 for(const [id,path,text]of snippets)has(id,path,text);
 check('coordinator/single_compile_helper_invocation',(R(coordinator).match(/child\(plan\['compiler_command'\]/g)||[]).length,1);
 check('coordinator/Git_identifier_widths',[...R(coordinator).matchAll(/\[0-9a-f\]\{(\d+)\}/g)].map(x=>Number(x[1])).filter(x=>x!==64),[40,40]);
 check('restorer/Git_identifier_widths',[...R(restorer).matchAll(/\[0-9a-f\]\{(\d+)\}/g)].map(x=>Number(x[1])).filter(x=>x!==64),[40,40,40]);
 check('coordinator/source_size_guard_count',(R(coordinator).match(/plan\['source_sha256'\], 4184/g)||[]).length,2);
 check('future/operations_status',[p.required_review_status,request.required_status,request.required_review_fields.status],Array(3).fill('PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_TERM_SPLIT_REPAIR1_HOSTED_FIRST_COMPILE_PACKET'));
 check('future/compile_status',[p.required_compile_review_status,request.required_compile_status,request.required_review_fields.compile_status],Array(3).fill('PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_TERM_SPLIT_REPAIR1_COMPILE_SOURCE'));
 check('future/decoder_status',[p.required_decoder_review_status,request.required_decoder_status,request.required_review_fields.decoder_status,dr.required_status,contract.required_review_status,intake.required_source_review_status],Array(6).fill('PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_TERM_SPLIT_REPAIR1_OWNED_COMPILE_STDOUT_DECODER_SOURCE'));
 const dec=R(decoder),prod=R(producer);
 const dBlock=dec.slice(dec.indexOf('  const selections=['),dec.indexOf('  const absentStatuses='));
 const pBlock=prod.slice(prod.indexOf('    selections = ['),prod.indexOf("    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"));
 const dRows=[...dBlock.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(x=>({role:x[1],root:x[2],suffix:x[3]}));
 const pRows=[...pBlock.matchAll(/\('([^']+)', (package|[A-Z]+) \/ '([^']+)', (workspace|[A-Z]+)\)/g)].map(x=>({role:x[1],root:x[2]==='package'?'PACKAGE':x[2],suffix:'/'+x[3],owned_root:x[4]}));
 check('decoder/ordered_role_count',[dRows.length,pRows.length,projection.roles.length,exports.ordered_roles.length],[23,23,23,23]);
 for(let i=0;i<23;i++){
  const row=projection.roles[i],d=dRows[i],pr=pRows[i],ex=exports.ordered_roles[i];
  check('decoder/role/'+i+'/decoder_expression',d,{role:row.role,root:row.root,suffix:row.suffix});
  check('decoder/role/'+i+'/producer_expression',pr,row.producer_expression);
  check('decoder/role/'+i+'/projection_path',row.path,projection.roots[row.root]+row.suffix);
  check('decoder/role/'+i+'/export_expression',ex,{role:row.role,path_expression:(pr.root==='PACKAGE'?'package':pr.root)+" / '"+pr.suffix.slice(1)+"'",owned_root_expression:pr.owned_root});
 }
 const D='/workspace/scratch/41adaf5a294f/candidate110_seven_cell/term_split_repair1_compile';
 check('decoder/current_roots',projection.roots,{ROOT:'/workspace/scratch/41adaf5a294f',D,STATE:D+'/hosted_first_compile',STAGING:'/tmp/p196_candidate110_seven_cell_term_split_repair1_compile_staging/Candidate110SevenCellObstruction/attempt_0001',ATTEMPT:D+'/compile_history/Candidate110SevenCellObstruction/attempt_0001',PACKAGE:intake.expected_workspace+'/'+p.package});
 has('decoder/current_function',decoder,'function '+p.decoder_function_name+'(log) {');
 has('decoder/current_schema',decoder,"v.schema==='"+contract.protocol_schema+"'");
 has('producer/current_schema',producer,"'schema': '"+contract.protocol_schema+"'");
 has('decoder/wholeUTF8_first',decoder,'const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;');
 check('decoder/wholeUTF8_precedes_JSON',dec.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES=")<dec.indexOf("log.split('\\n')")&&dec.indexOf("log.split('\\n')")<dec.indexOf('JSON.parse('),true);
 has('decoder/key_order_independent_marker',decoder,`if(!line.includes('"kind":"OWNED_'))continue;`);
 has('producer/canonical_sorted_JSON',producer,"json.dumps(value, sort_keys=True, separators=(',', ':'))");
 has('decoder/current_file_total_chunk_gate',decoder,'v.files_planned===23&&v.maximum_file_bytes===4194304&&v.maximum_total_bytes===16777216&&v.chunk_bytes===3072');
 has('decoder/current_terminal_count',decoder,"begin&&!active&&records.length===23");
 has('decoder/no_proof_inference',decoder,"original_proof_stage_status:'NOT_INFERRED',proof_acceptance:false");
 for(const [key,expected]of Object.entries({maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072})){
  check('decoder/bounds/'+key,[contract[key],projection[key],intake[key],exports[key],dr.required_review_fields[key]],Array(5).fill(expected));
 }
 check('decoder/role_bound',[contract.roles,intake.roles,exports.role_count,projection.role_count,dr.required_review_fields.decoder_roles],[23,23,23,23,23]);
 check('decoder/source_identity',contract.decoder,{path:decoder,...F[decoder].pin,function_name:p.decoder_function_name});
 check('decoder/producer_identity',contract.producer,{path:producer,...F[producer].pin});
 check('decoder/current_mathematical_binding',[contract.current_source_commit,contract.current_source_sha256,contract.current_source_bytes],[p.compile_preparation_commit,p.source_sha256,p.source_bytes]);
 check('decoder/actual_tuple_unbound',Object.values(contract.actual_tuple),Array(Object.keys(contract.actual_tuple).length).fill(null));
 check('decoder/Root_owned_future_binding',[contract.invocation_owner,contract.actual_binding_required_before_sole_decoder_invocation,contract.execution_authorized],['Root41ada',true,false]);
 check('intake/new_original_limit',[intake.original_log_request_limit,intake.decoder_invocation_limit,intake.compiler_calls,intake.decoder_calls,intake.original_log_requests],[1,1,0,0,0]);
 check('intake/header_boundary',[intake.bounded_header_observer.maximum_headers,intake.bounded_header_observer.maximum_selected_bytes,intake.bounded_header_observer.key_order_independent,intake.bounded_header_observer.chunk_payloads_forbidden],[2,16384,true,true]);
 check('intake/prior_original_closed',[intake.prior_failed_original.original_requests,intake.prior_failed_original.decoder_invocations,intake.prior_failed_original.archive_requests,intake.prior_failed_original.permanently_closed,intake.prior_original_must_never_be_reopened],[1,1,0,true,true]);
 return {schema:'p196.independent.seven_cell.repair1.current_control_checks.v1',records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,source_program_evaluations:0,decoder_invocations:0,fixtures:0,old_checks_replayed:0};
}
