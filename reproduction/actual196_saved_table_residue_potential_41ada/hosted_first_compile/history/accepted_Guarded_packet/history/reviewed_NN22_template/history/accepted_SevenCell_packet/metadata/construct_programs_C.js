function constructSevenCellProgramsC(input,H){
 const C=input.config,A=input.data,B=input.programs,out={},pins={},checks=[],derivations=[];
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),allPin=p=>pins[p]||B.pins[p]||A.pins[p];
 function ck(id,pass,actual,expected){checks.push({id,pass:!!pass,actual,expected});if(!pass){const e=new Error(id);e.checks=checks;e.partial={out,pins,derivations};throw e;}}
 function put(path,x,raw=false){const s=raw?x:json(x);out[path]=s;pins[path]={path,...H.pinText(s)};return pins[path];}
 const desc=p=>({path:p.path,bytes:p.bytes,sha256:p.sha256});
 const maps=[
 ["P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeSuccessorNormalization","P196/FoldedDFAMonitor/NativeRefinements/"+C.name],
 ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization",C.module],
 ["Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization",C.namespace],
 ["native_successor_normalization","candidate110_seven_cell"],["native-successor-normalization","candidate110-seven-cell"],
 ["NativeSuccessorNormalization",C.name],["NATIVE_SUCCESSOR_NORMALIZATION","CANDIDATE110_SEVEN_CELL_OBSTRUCTION"]];
 const rename=x=>maps.reduce((s,[a,z])=>s.split(a).join(z),x);
 function builder(path){
  const raw=input.donor[path];let s=raw;const edits=[];
  function edit(before,after,expected){const positions=[];let at=0;while((at=s.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}ck("C literal "+path+" #"+edits.length,before.length>0&&positions.length>0&&(expected===undefined||positions.length===expected),positions.length,expected??"positive");edits.push({before,after,count:positions.length,positions});s=s.split(before).join(after);}
  function finish(){let back=s;for(const e of [...edits].reverse())for(let i=e.positions.length-1;i>=0;i--){const at=e.positions[i]+i*(e.after.length-e.before.length);ck("C inverse span "+path+" "+i,back.slice(at,at+e.after.length)===e.after,true,true);back=back.slice(0,at)+e.before+back.slice(at+e.after.length);}ck("C inverse "+path,back===raw,H.pinText(back),H.pinText(raw));const p=put(path,s,true);derivations.push({path,parent:{commit:C.donor_commit,path:C.donor_prefix+"/"+path},original:H.pinText(raw),result:p,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),edits,forward_exact:true,inverse_exact:true});return p;}
  for(const [a,z]of maps)if(s.includes(a))edit(a,z);
  return{edit,finish,get raw(){return s;}};
 }
 const producer=B.producer,decoder=B.decoder,functionName="decode"+C.name+"OwnedCompileDiagnostics",schema="p196-candidate110-seven-cell-owned-original-stage-stdout-v1";
 const projection={schema:"p196-candidate110-seven-cell-owned-roles-v1",status:"SOURCE_ONLY_EXACT_PRODUCER_DECODER_PATHS",producer_sha256:producer.sha256,decoder_sha256:decoder.sha256,input_schema:schema,role_count:23,roots:B.roots,roles:B.roles,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_log_utf8_bytes:67108864,source_only:true,producer_calls:0,decoder_calls:0,actual_workspace:null};
 const rolePin=put("decoder/role_projection.json",projection);
 const dc={schema:"p196-candidate110-seven-cell-owned-first-compile-decoder-source-contract-v1",status:"SOURCE_ONLY_PENDING_INDEPENDENT_SOURCE_REVIEW",decoder:{...decoder,function_name:functionName},producer,role_projection:desc(rolePin),required_review_status:C.required_decoder_status,protocol_schema:schema,parent:{source_commit:C.parent_decoder_commit,source_review_commit:C.parent_decoder_review_commit,decoder:H.pinText(input.parent.decoder),producer:H.pinText(input.parent.producer),review:H.pinText(input.parent.review)},byte_helpers_unchanged:5,whole_UTF8_preparse_gate_unchanged:true,whole_UTF8_preparse_gate_bytes:566,roles:23,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_log_utf8_bytes:67108864,current_source_commit:C.source_commit,current_source_sha256:A.source_pin.sha256,current_source_bytes:A.source_pin.bytes,module:C.module,endpoints:C.endpoints,accepted_dependencies:13,target_closure:14,current_owned_runtime:C.runtime,actual_tuple:{source_commit:null,run_id:null,job_id:null,attempt:null,event:null,workflow_path:null,workspace:null,original_log:null,artifact:null},invocation_owner:"Root41ada",actual_binding_required_before_sole_decoder_invocation:true,proof_status_inferred_from_records:false,decoder_calls:0,producer_calls:0,fixtures:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_log_requests:0,original_archive_requests:0,execution_authorized:false};
 const dcPin=put("decoder/new_source_contract.json",dc);
 const exportC=JSON.parse(rename(input.donor["stdout_export_contract.json"]));Object.assign(exportC,{producer,input_schema:schema,decoder_source:{...decoder,function_name:functionName},role_projection:desc(rolePin),maximum_original_log_utf8_bytes:67108864,actual_original_log:null});put("stdout_export_contract.json",exportC);
 const contract=JSON.parse(rename(input.donor["compile_source/first_compile_contract.json"]));
 Object.assign(contract,{source_boundary_commit:C.source_commit,source_sha256:A.source_pin.sha256,source_bytes:3410,source_review_sha256:A.peer_pin.sha256,source_review_status:"PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_SOURCE_API",Root_source_API_commit:C.Root_API_commit,Root_source_API_review_sha256:A.Root_API_pin.sha256,harness_sha256:B.pins["compile_source/harness/compile_new_module.py"].sha256,execution_inputs_sha256:A.pins["compile_source/harness/execution_inputs.json"].sha256,inventory_sha256:A.pins["compile_source/harness/import_inventory.json"].sha256,endpoint_plan_sha256:A.pins["compile_source/harness/endpoint_plan.json"].sha256,requirements_sha256:A.pins["requirements.json"].sha256,accepted_import_receipt_sha256:A.pins["accepted_imports.json"].sha256,protected_paths:35,prospective_compile_protection_entries:36,endpoints:C.endpoints});
 const contractPin=put("compile_source/first_compile_contract.json",contract);
 let b=builder("install_new_source.py");
 b.edit(H.pinText(input.donor["compile_source/first_compile_contract.json"]).sha256,contractPin.sha256,1);
 b.edit("8511a88e4aed5000bd89f6c436922a2d66d89238",C.source_commit,1);
 b.edit("==33","==35",1);b.edit("ff20e9d7af5dc52a7bc8ab576633f34dd31b796188cce6fa795892318bd80e4a",A.source_pin.sha256,1);b.finish();
 const plan=JSON.parse(rename(input.donor["plan.json"]));
 Object.assign(plan,{branch:C.branch,workflow_path:C.workflow,package:C.prefix,parent_source_prefix:C.source_prefix,compile_preparation_commit:C.source_commit,parent_source_inventory_sha256:A.pins["history/parent_source_inventory.json"].sha256,parent_source_files:6,endpoints:C.endpoints,source_sha256:A.source_pin.sha256,source_bytes:3410,source_api_review_sha256:A.peer_pin.sha256,source_preparation_review_sha256:A.peer_pin.sha256,source_api_review_commit:C.peer_API_commit,Root_source_API_commit:C.Root_API_commit,Root_source_api_review_sha256:A.Root_API_pin.sha256,protected_paths:35,distinct_payloads:35,prospective_compile_protection_entries:36,required_review_status:C.required_ops_status,required_compile_review_status:C.required_compile_status,required_decoder_review_status:C.required_decoder_status,owned_stdout_decoder:{...decoder,function_name:functionName},decoder_function_name:functionName,decoder_sha256:decoder.sha256,decoder_contract_sha256:dcPin.sha256,decoder_role_projection_sha256:rolePin.sha256,stdout_export_contract_sha256:pins["stdout_export_contract.json"].sha256,producer_sha256:producer.sha256,source_preparation_review_role:"Exact independent SevenCell source/API review and Root adoption; only the accepted Core closure",operations_parent_commit:C.donor_commit,operations_parent_review_sha256:null,operations_parent_review_locator_status:"HISTORICAL_ACCEPTED_REVIEW_LOCATOR_RECOVERY_PENDING",accepted_import_source_inventory_sha256:A.pins["reference/accepted_source_inventory.json"].sha256,checkout_payload_tree:A.counts.checkout_tree,checkout_payload_count:20,checkout_payload_bytes:A.counts.checkout_bytes,checkout_maximum_payload_bytes:A.counts.checkout_maximum,checkout_original_records_unchanged:false,checkout_accepted_pairs_and_tools_unchanged:true,canonical_p196_import_pairs_unchanged:26,source_proof_status:"UNCOMPILED",global_21_state_nonexistence_claimed:false});
 const pairs={workflow_sha256:"workflow.yml.draft",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json"};
 for(const [k,p]of Object.entries(pairs)){ck("C current plan input "+k,!!allPin(p),p,"present");plan[k]=allPin(p).sha256;}
 plan.compile_source_files=plan.compile_source_files.map(r=>{const p=allPin("compile_source/"+r.path);ck("C installed source descriptor "+r.path,!!p,r.path,"present");return{path:r.path,sha256:p.sha256,bytes:p.bytes};});
 Object.assign(plan.stdout_diagnostic,{sha256:producer.sha256,maximum_original_log_utf8_bytes:67108864});
 const planPin=put("plan.json",plan);
 b=builder("run_first_compile.py");
 b.edit(H.pinText(input.donor["plan.json"]).sha256,planPin.sha256,1);
 b.edit("PROTECTED_COUNT = int('33')","PROTECTED_COUNT = int('35')",1);
 b.edit("len(parent_inventory['files']) == 30","len(parent_inventory['files']) == 6",1);
 b.edit("All thirty unchanged reviewed normalization source-preparation files","All six unchanged reviewed SevenCell source/API preparation files",1);
 b.edit(", 13859)",", 3410)",2);
 for(let i=0;i<3;i++)b.edit(C.namespace+"."+["valid_fold_ready","successor_fold_eq_stepWord","native_edge_admitted"][i],C.endpoints[i],1);
 b.edit("'p196_seed196_constructor_accepted_closure_guard'","'p196_candidate110_seven_cell_accepted_closure_guard'",1);
 const oldBind="'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256']}";
 const newBind=[
 "'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],",
 "                'Root_source_api_review_sha256': plan['Root_source_api_review_sha256'],",
 "                'producer_sha256': plan['producer_sha256'],",
 "                'decoder_sha256': plan['decoder_sha256'],",
 "                'decoder_contract_sha256': plan['decoder_contract_sha256'],",
 "                'decoder_role_projection_sha256': plan['decoder_role_projection_sha256'],",
 "                'stdout_export_contract_sha256': plan['stdout_export_contract_sha256'],",
 "                'original_intake_binding_contract_sha256': digest(package / 'original_intake_binding_contract.json')}"].join("\n");
 b.edit(oldBind,newBind,1);
 const gateAnchor="    bindings = {'plan_sha256': PLAN_SHA,";
 const gate=[
 "    need(review['compile_status'] == plan['required_compile_review_status'] and",
 "         review['decoder_status'] == plan['required_decoder_review_status'] and",
 "         review['decoder_function_name'] == plan['decoder_function_name'] and",
 "         review['producer_sha256'] == plan['producer_sha256'] and",
 "         review['decoder_sha256'] == plan['decoder_sha256'],",
 "         'Current independent compile and bounded decoder source gates')",
 "    checked(package / 'print_retained_diagnostics.py', plan['producer_sha256'])",
 "    checked(package / 'decoder/decode_owned_original.js', plan['decoder_sha256'])",
 "    checked(package / 'decoder/new_source_contract.json', plan['decoder_contract_sha256'])",
 "    checked(package / 'decoder/role_projection.json', plan['decoder_role_projection_sha256'])",
 "    checked(package / 'stdout_export_contract.json', plan['stdout_export_contract_sha256'])",
 ""].join("\n");
 b.edit(gateAnchor,gate+gateAnchor,1);
 b.finish();
 const intake={schema:"p196-candidate110-seven-cell-original-intake-binding-contract-v1",status:"INERT_SOURCE_ONLY_ACTUAL_TUPLE_UNBOUND",repository:C.repository,branch:C.branch,workflow_path:C.workflow,reviewed_source_commit:C.source_commit,module:C.module,source:desc(A.source_pin),plan:desc(planPin),coordinator:desc(pins["run_first_compile.py"]),producer:desc(producer),decoder:{...desc(decoder),function_name:functionName},decoder_contract:desc(dcPin),fixed_role_projection:desc(rolePin),required_source_review_status:C.required_decoder_status,expected_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",actual_workspace:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_event:null,actual_original_log:null,actual_artifact:null,roles:23,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,original_intake_owner:"Root41ada",original_log_request_limit:1,decoder_invocation_limit:1,artifact_body_scope:"NONE_AUTHORIZED_BY_THIS_CONTRACT",before_original_intake:["Exact immutable source and single parent","Unique current push run and attempt-one job","Independent current operations and decoder source acceptance","Permanently reserve original request before dispatch"],after_raw_custody:["Compute whole UTF8 bytes, SHA256 and framed Git identity before protocol parsing","Publish exact original bytes before semantic reading","Independently bind observed workspace and exact tuple","Use a key-order-independent bounded at-most-two-header metadata observer before the separately accepted decoder"],bounded_header_observer:{maximum_headers:2,maximum_selected_bytes:16384,key_order_independent:true,chunk_payloads_forbidden:true,unobserved_until_actual_raw:true},proof_acceptance_from_presence:false,compiler_calls:0,checker_calls:0,proof_calls:0,decoder_calls:0,producer_calls:0,original_log_requests:0,original_archive_requests:0,actual_compiler_status:null,actual_object:null,full_kernel_acceptance:false,activation_owner:"Root41ada",execution_authorized:false};put("original_intake_binding_contract.json",intake);
 return{out,pins,checks,derivations,contract,plan,decoder_contract:dc,intake,role_projection:projection,program_digest_pairs:pairs};
}
