function validateBridgeSourceStaging(input, H) {
  const checks = [];
  const canonical = x => Array.isArray(x) ? '[' + x.map(canonical).join(',') + ']' :
    x && typeof x === 'object' ? '{' + Object.keys(x).sort().map(k => JSON.stringify(k) + ':' + canonical(x[k])).join(',') + '}' : JSON.stringify(x);
  const eq = (a,b) => canonical(a) === canonical(b);
  const ok = (name,pass,detail=null) => checks.push({name,pass:pass===true,detail});
  const F=input.files,A=input.aliases,C=input.config,J=p=>JSON.parse(F[p]);
  for (const [path,raw] of Object.entries(F)) {
    const id=H.identity(raw),d=A[path];
    ok('current_raw_identity', !!d && id.sha256===d.sha256 && id.git_blob===d.git_blob && id.bytes===d.bytes,path);
  }
  const parent=J('history/corrected_edge_operations/source_manifest.json');
  for(const d of parent.files) {
    const row=A['history/corrected_edge_operations/'+d.path],actual=input.parent_tree.find(x=>x.path===d.path);
    ok('retained_parent_identity',!!row&&!!actual&&row.git_blob===d.git_blob&&row.sha256===d.sha256&&row.bytes===d.bytes&&actual.sha===d.git_blob&&actual.size===d.bytes&&actual.mode==='100644',d.path);
  }
  ok('entire_corrected_parent',input.parent_tree.filter(x=>x.type==='blob').length===678&&input.parent_tree_sha==='c49ba044d95a578d086ae31d0fa39a409aaf084a');
  const peer=J('reference/corrected_edge_operations_review.json');
  ok('accepted_corrected_parent_peer',peer.reviewed_commit===C.operations_parent.commit&&peer.status==='PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_HOSTED_FIRST_COMPILE_PACKET'&&C.operations_parent.commit==='847e37becf9dc77e86ccfe235178e5f9752da343');
  const oldPlan=J('history/corrected_edge_operations/plan.json'),oldRestorer=F['history/corrected_edge_operations/restore_inputs.py'];
  ok('corrected_parent_checkout_tree',oldRestorer.includes("CHECKOUT_TREE = '"+oldPlan.checkout_payload_tree+"'")&&oldPlan.checkout_payload_tree==='a7684bc67dcd8ca7f46859d3be99b678bb1baa43');
  const sourceInventory=J('metadata/source_preparation_inventory.json');
  ok('all_original_source_paths',sourceInventory.files.length===28&&sourceInventory.commit===C.source_commit);
  for(const row of sourceInventory.files) {
    const id=H.identity(F['source_preparation/'+row.path]);
    ok('original_source_raw_identity',eq(id,{sha256:row.sha256,bytes:row.bytes,git_blob:row.git_blob}),row.path);
  }
  const lean=F['compile_source/NativeEdgeAdmissionBridge.lean.txt'];
  ok('exact_mathematical_source',eq(H.identity(lean),C.source)&&lean===F['source_preparation/lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeEdgeAdmissionBridge.lean']);
  const api=J('reference/root_source_api_review.json');
  ok('actual_source_api',api.status==='PASS_NATIVE_EDGE_ADMISSION_BRIDGE_SOURCE_API'&&api.reviewed_commit===C.source_commit&&api.source_sha256===C.source.sha256&&api.source_bytes===6224&&api.endpoint_count===3&&api.all_checks_pass===true);
  ok('historical_source_scope',api.accepted_import_module_count===30&&api.pending_import_module_count===3&&api.all_import_module_count===33&&api.target_closure_module_count===34);
  const contract=J('acceptance_contracts.json');
  for(const [key,v] of Object.entries(contract.source_api.required_fields)) ok('actual_source_api_selector',eq(api[key],v),key);
  const inv=J('compile_source/harness/import_inventory.json'),hist=J('source_preparation/import_inventory.json'),binding=J('source_dependency_binding.json');
  ok('current_known_pending_scope',inv.accepted_dependency_modules===32&&inv.pending_full_dependency_modules===1&&inv.required_dependency_modules===33&&inv.prospective_total_module_closure===34&&inv.modules.length===33&&binding.accepted_modules.length===32&&binding.pending_modules.length===1);
  const all=Object.fromEntries(inv.modules.map(r=>[r.module,r]));
  ok('no_duplicate_imports',Object.keys(all).length===33);
  const visited=new Set(),todo=[...inv.direct_p196_imports];
  while(todo.length){const n=todo.pop();if(visited.has(n))continue;if(!all[n]){ok('closed_graph',false,n);break;}visited.add(n);todo.push(...all[n].direct_p196_imports);}
  ok('exact_33_module_graph',visited.size===33&&Object.keys(all).every(n=>visited.has(n))&&!visited.has(C.module));
  const oldInv=J('history/corrected_edge_operations/compile_source/harness/import_inventory.json');
  for(const row of oldInv.modules)ok('31_parent_pairs_unchanged',eq(all[row.module],row),row.module);
  const oldHist=J('history/corrected_edge_operations/reference/current_custody_inventory.json'),custody=Object.fromEntries(oldHist.modules.map(r=>[r.module,r]));
  for(const row of hist.modules)ok('30_original_custody_rows',eq(row,custody[row.module]),row.module);
  const edge=all['P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation'];
  for(const key of ['object_sha256','object_bytes','object_git_blob','actual_compile_receipt','actual_official_receipt','independent_strict_review','root_strict_adoption','independent_full_review','root_full_acceptance'])ok('edge_actual_slot_null',edge[key]===null,key);
  ok('exact_pending_edge_source',edge.source_sha256==='9886a7186bdd4a244b9b13efc744ee78c71cdcb355635c0d0d752fbf286ca4a3'&&edge.source_bytes===14835&&edge.full_acceptance_pending===true);
  const nr=J('reference/native_full/root_full_acceptance.json'),pr=J('reference/prefix_full/root_full_acceptance.json'),report=J('reference/native_full/official_report.json');
  ok('genuine_native_full',nr.status==='PASS_NATIVE_SUCCESSOR_NORMALIZATION_ORIGINAL_FULL_ACCEPTANCE'&&nr.full_kernel_acceptance===true&&nr.accepted_dependencies===13&&nr.total_closure===14&&nr.source_recompiles===0&&nr.same_object_replays===1);
  ok('genuine_prefix_full',pr.status==='PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_ORIGINAL_FULL_ACCEPTANCE'&&pr.full_kernel_acceptance===true&&pr.same_object_replays===1);
  for(const[name,pair]of Object.entries(report.complete_closure))ok('native_actual_closure_in_union',!!all[name]&&all[name].source_sha256===pair.source&&all[name].object_sha256===pair.object,name);
  const gates=J('additional_full_gates.json');
  ok('additional_gate_current_boundary',gates.full_acceptance_pending===true&&gates.gates.length===2&&gates.gates[0].full_acceptance_pending===false&&gates.gates[1].full_acceptance_pending===true);
  const selected=(v,path)=>path.reduce((x,k)=>x[k],v),ng=gates.gates[0];
  const roleDocs=Object.fromEntries(Object.entries(ng.actual).map(([role,d])=>[role,J(d.path)]));
  for(const[role,d]of Object.entries(ng.actual)){ok('native_actual_role_identity',H.identity(F[d.path]).sha256===d.sha256&&H.identity(F[d.path]).bytes===d.bytes,role);ok('native_actual_role_schema_status',roleDocs[role].schema===ng.schemas[role]&&roleDocs[role].status===ng.statuses[role],role);}
  const pins=Object.fromEntries(Object.entries(ng.actual).map(([k,d])=>[k,d.sha256]));
  const expected={module:ng.module,source_sha256:ng.source_sha256,object_sha256:ng.object_sha256,object_bytes:ng.object_bytes,compile_receipt_sha256:ng.compile_receipt_sha256,primary_sha256:pins.primary,official_receipt_sha256:pins.official_receipt,invocation_receipt_sha256:pins.invocation_receipt,official_report_sha256:pins.official_report,full_kernel_acceptance:true,official_replay_count:1,endpoints:ng.endpoints,accepted_dependencies:13,target_closure:14};
  ok('native_complete_root_selector_set',eq(Object.keys(expected).sort(),Object.keys(ng.root_selectors).sort()));
  for(const[k,v]of Object.entries(expected))ok('native_genuine_full_selector',eq(selected(nr,ng.root_selectors[k]),v),k);
  for(const field of ['actual','schemas','statuses'])for(const[k,v]of Object.entries(gates.gates[1][field]))ok('edge_future_role_null',v===null,field+'/'+k);
  const oldReq=J('history/corrected_edge_operations/requirements.json'),known=J('known_restoration_inputs.json'),by=Object.fromEntries(known.destinations.map(r=>[r.path,r]));
  ok('84_known_2_pending_paths',known.known_paths===84&&known.pending_destinations.length===2&&known.prospective_paths===86&&known.prospective_compile_protections===87&&Object.keys(by).length===84);
  for(const row of oldReq.destinations)ok('old75_destinations_exact',eq(by[row.path],row),row.path);
  for(const[key,v]of Object.entries(oldReq.contents))ok('old75_contents_exact',eq(known.contents[key],v),key);
  for(const row of known.destinations){const p=known.contents[row.content_key];ok('known_destination_payload',!!p&&p.sha256===row.sha256&&p.bytes===row.bytes&&row.content_key===row.sha256,row.path);}
  for(const p of known.pending_destinations)ok('pending_payload_no_synthetic_identity',p.sha256===null&&p.bytes===null&&p.git_blob===null,p.role);
  const sourceInputs=J('compile_source/harness/execution_inputs.json');
  ok('known_input_projection',eq(sourceInputs.protected_files,known.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})))&&sourceInputs.requirements_sha256===null);
  let operationCount=0,replacementCount=0;
  for(const [path,d] of Object.entries(input.derivations)){
    const base=F['history/corrected_edge_operations/'+d.parent_path.slice(C.operations_parent.prefix.length+1)];let t=base;
    for(const op of d.operations){const n=t.split(op.before).length-1;ok('forward_occurrence',n===op.occurrences,path+'/'+op.label);t=t.split(op.before).join(op.after);}
    ok('exact_forward_program',t===F[path],path);
    for(const op of [...d.operations].reverse()){const n=t.split(op.after).length-1;ok('inverse_occurrence',n===op.occurrences,path+'/'+op.label);t=t.split(op.after).join(op.before);}
    ok('exact_inverse_program',t===base,path);operationCount+=d.operation_count;replacementCount+=d.replacement_count;
  }
  ok('exact_total_derivations',Object.keys(input.derivations).length===7&&operationCount===70&&replacementCount===118);
  const slots=J('template_slot_contract.json');
  ok('all_13_binding_slots_null',Object.keys(slots.slots).length===13&&Object.values(slots.slots).every(r=>r.value===null));
  for(const[token,row]of Object.entries(slots.slots))for(const x of row.occurrences)ok('exact_template_slot_occurrences',F[x.path].split(token).length-1===x.count,token+'/'+x.path);
  const additional=F['templates/additional_full_gate.py.inc'],coordinator=F['templates/run_first_compile.py.template'];
  ok('pending_gate_before_provider_context',coordinator.indexOf('additional_full = require_additional_full_dependencies(package, plan)')<coordinator.indexOf('workspace, parent_inventory, provenance = context(package, plan, evidence)'));
  ok('complete_additional_gate_inserted',coordinator.includes(additional)&&additional.includes("plan['additional_full_acceptance_pending'] is False"));
  ok('unchanged_prefix_gate',coordinator.includes(F['history/corrected_edge_operations/run_first_compile.py'].slice(F['history/corrected_edge_operations/run_first_compile.py'].indexOf('def require_prefix_full('),F['history/corrected_edge_operations/run_first_compile.py'].indexOf('def execute('))));
  const producer=F['templates/print_retained_diagnostics.py'];
  ok('bounded_stdout_producer',producer.includes('MAX_FILE_BYTES = 4 * 1024 * 1024')&&producer.includes('MAX_TOTAL_BYTES = 16 * 1024 * 1024')&&producer.includes('CHUNK_BYTES = 3072'));
  ok('inert_workflow_path',Object.keys(F).every(p=>!p.startsWith('.github/workflows/')));
  ok('exact_two_helper_aliases',F['helpers/download_bootstrap_artifacts.py']===F['history/corrected_edge_operations/helpers/download_bootstrap_artifacts.py']&&F['helpers/restore_runtime_portable.py']===F['history/corrected_edge_operations/helpers/restore_runtime_portable.py']);
  const ps=J('preparation_status.json');
  for(const key of ['subject_calls','compiler_calls','checker_calls','proof_calls','decoder_calls','original_log_calls','original_artifact_calls','old_import_compiles','old_proof_replays'])ok('zero_preparation_execution',ps[key]===0,key);
  ok('future_execution_unbound',ps.execution_authorized===false&&ps.actual_edge_object===null&&ps.actual_target_object===null&&ps.actual_target_compile_receipt===null&&ps.actual_target_source_commit===null&&ps.actual_target_run_id===null&&ps.actual_target_job_id===null);
  return {schema:'p196-native-edge-admission-bridge-inert-source-metadata-checks-v1',status:checks.every(x=>x.pass)?'PASS_INERT_SOURCE_METADATA_ONLY':'FAIL',checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),records:checks,source_only:true,source_api_re_reviewed:false,target_elaborated:false,subject_calls:0,compiler_calls:0,decoder_calls:0,proof_calls:0,execution_authorized:false};
}
return {validateBridgeSourceStaging};
