function verifyFreshSymbolCurrentMetadata(o,h) {
 const {cfg,F,dc,state,donorRows,canonical}=o;
 const checks=[],derivations=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,actual,expected)=>{const pass=eq(actual,expected);checks.push({id,status:pass?"PASS":"FAIL",actual,expected});return pass;};
 const needText=(id,path,text,count=1)=>check(id,F[path].raw.split(text).length-1,count);
 const get=p=>F[p].value||JSON.parse(F[p].raw),old=p=>dc[p].value||JSON.parse(dc[p].raw);
 for(const [path,current]of Object.entries(state.programs)) {
  let s=dc[path].raw;const ops=[];
  for(const [i,op] of state.operations[path].entries()) {
   const offsets=[];let at=0;
   while((at=s.indexOf(op.before,at))>=0){offsets.push(at);at+=op.before.length;}
   check(path+"/operation/"+i+"/count",offsets.length,op.count);
   const beforePin=h.pinText(s);s=s.split(op.before).join(op.after);
   ops.push({...op,occurrences:offsets.map((before_offset,n)=>({before_offset,after_offset:before_offset+n*(op.after.length-op.before.length)})),input:beforePin,output:h.pinText(s)});
  }
  check(path+"/complete_forward",h.pinText(s),h.pinText(current));
  let inverse=s;
  for(let j=ops.length-1;j>=0;j--){
   const op=ops[j];for(let n=op.occurrences.length-1;n>=0;n--){
    const at=op.occurrences[n].after_offset;
    if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Positional inverse source span mismatch "+path+"/"+j);
    inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
   }
   check(path+"/operation/"+j+"/inverse",h.pinText(inverse),op.input);
  }
  check(path+"/complete_inverse",h.pinText(inverse),dc[path].pin);
  derivations.push({schema:"p196.exact_source_literal_derivative.v1",path,donor:{commit:o.donor.commit,path,...dc[path].pin},current:F[path].pin,operations:ops,operation_count:ops.length,substitution_count:ops.reduce((s,x)=>s+x.count,0),forward_exact:current===s,inverse_exact:inverse===dc[path].raw,inverse_rule:"Apply recorded occurrences from the end using exact after_offset, then reverse operation order.",subject_evaluations:0});
 }
 const req=get("requirements.json"),inputs=get("compile_source/harness/execution_inputs.json"),inv=get("compile_source/harness/import_inventory.json"),sourceInv=get("reference/accepted_source_inventory.json"),plan=get("plan.json"),ct=get("compile_source/first_compile_contract.json"),index=get("checkout_payload_index.json");
 check("target/exact_source",F["compile_source/"+cfg.name+".lean.txt"].pin,cfg.source);
 const source=F["compile_source/"+cfg.name+".lean.txt"].raw;
 check("target/direct_imports",source.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 check("target/existing_ordered_axiom_prints",source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>cfg.namespace+"."+x.slice(14)),cfg.endpoints);
 check("target/no_added_axiom_prints",plan.new_target_axiom_print_commands_added,0);
 check("target/no_source_audit_mutation",plan.target_source_modified_for_audit,false);
 check("imports/unchanged_inventory",inv.modules,old("compile_source/harness/import_inventory.json").modules);
 check("imports/unchanged_source_inventory",sourceInv.modules,old("reference/accepted_source_inventory.json").modules);
 check("imports/row_count",inv.modules.length,13);
 check("imports/closure_bound",[plan.accepted_dependencies,plan.target_closure,plan.pending_full_dependencies],[13,14,0]);
 const names=new Set(inv.modules.map(x=>x.module)),seen=new Set();
 function walk(n){if(seen.has(n))return;seen.add(n);const row=inv.modules.find(x=>x.module===n);if(!row)throw Error("Missing imported module "+n);for(const a of row.direct_p196_imports)walk(a);}
 walk("P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
 check("imports/exact_transitive_Core_closure",[...seen].sort(),[...names].sort());
 check("imports/unchanged_first_28_restore_rows",req.destinations.slice(0,28),old("requirements.json").destinations.slice(0,28));
 check("restoration/path_count",req.destinations.length,35);check("restoration/unique_paths",new Set(req.destinations.map(r=>r.path)).size,35);
 check("restoration/payload_count",Object.keys(req.contents).length,35);
 check("restoration/protection_exact_map",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 check("restoration/required_byte_sum",req.required_bytes,req.destinations.reduce((s,r)=>s+r.bytes,0));
 check("restoration/unique_byte_sum",req.unique_bytes,Object.values(req.contents).reduce((s,r)=>s+r.bytes,0));
 for(const [i,r]of req.destinations.entries()) {
  const c=req.contents[r.content_key];check("restoration/"+i+"/payload_identity",[c.sha256,c.bytes],[r.sha256,r.bytes]);
  if(i<28)check("restoration/"+i+"/retained_locator",c,old("requirements.json").contents[r.content_key]);
  if(c.kind==="git_blob") {
   const alias=F["checkout_payloads/"+r.sha256];check("restoration/"+i+"/checkout_identity",alias.pin,{bytes:r.bytes,sha256:r.sha256,git_blob:c.blob});
   if(c.package_path)check("restoration/"+i+"/package_alias",F[c.package_path].pin,alias.pin);
  }
 }
 const contract=get("acceptance_contracts.json");
 for(const [field,value]of Object.entries(contract.source_api.required_fields))check("API/peer/"+field,o.peer.value[field],value);
 for(const [field,value]of Object.entries(contract.Root_source_api.required_fields))check("API/Root/"+field,o.root.value[field],value);
 check("API/peer_current_source",contract.source_api.required_subject_commit,cfg.source_commit);
 check("API/Root_current_commit",contract.Root_source_api.accepted_commit,cfg.Root_API.commit);
 needText("API/Root_current_peer_commit_selector","require_actual_dependencies.py","root_review['independent_review_commit']",1);
 needText("API/Root_current_peer_record_selector","require_actual_dependencies.py","root_review['independent_review_record']['sha256']",1);
 needText("API/Root_uncompiled_selector","require_actual_dependencies.py","root_review['actual_compile'] is None",1);
 needText("API/Root_no_old_nested_selector","require_actual_dependencies.py","root_review['independent'][",0);
 const map=o.plan_field_paths;
 for(const [field,path]of Object.entries(map))check("plan/current_digest/"+field,plan[field],F[path].pin.sha256);
 for(const row of plan.compile_source_files)check("plan/compile_source/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},F["compile_source/"+row.path].pin);
 check("plan/compile_file_count",plan.compile_source_files.length,7);
 check("parent/exact_canonical_inventory",get("history/parent_source_inventory.json").files,canonical);
 check("parent/current_count",plan.parent_source_files,10);
 needText("parent/executable_count","run_first_compile.py","len(parent_inventory['files']) == 10",1);
 check("checkout/count",index.entries.length,20);
 check("checkout/sum",index.total_payload_bytes,index.entries.reduce((s,r)=>s+r.bytes,0));
 check("checkout/maximum",index.maximum_payload_bytes,Math.max(...index.entries.map(r=>r.bytes)));
 needText("checkout/current_sum_literal","restore_inputs.py","index['total_payload_bytes'] == "+index.total_payload_bytes,1);
 needText("checkout/current_index_hash","restore_inputs.py",F["checkout_payload_index.json"].pin.sha256,1);
 needText("checkout/current_index_bytes","restore_inputs.py","CHECKOUT_INDEX_BYTES = "+F["checkout_payload_index.json"].pin.bytes,1);
 needText("checkout/current_tree","restore_inputs.py",index.git_tree,1);
 needText("checkout/requirements_hash_two_uses","restore_inputs.py",F["requirements.json"].pin.sha256,2);
 const shape=get("expected_official_protection_shape.json");
 check("official/exact_fixed_current_shape",shape.original_fixed_files,inputs.protected_files);
 check("official/newly_bound_count",shape.newly_bound_paths.length,23);
 check("official/complete_unique_shape",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size,58);
 check("official/count_projection",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
 check("endpoints/current_plan",plan.endpoints,cfg.endpoints);
 check("endpoints/current_count",[plan.endpoint_count,ct.endpoint_count,plan.planned_fresh_endpoint_count,ct.planned_fresh_endpoint_count],[4,4,4,4]);
 check("endpoints/current_query",plan.fresh_imported_audit_query,"import "+cfg.module+"\n"+cfg.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 const short=cfg.endpoints.map(x=>x.split(".").pop()),literal=JSON.stringify(short).replaceAll('","','", "');
 needText("endpoints/wrapper_both_exact_lists","official/run_same_object.py",literal,2);
 needText("endpoints/coordinator_exact_list","run_first_compile.py",JSON.stringify(cfg.endpoints),1);
 needText("endpoints/invocation_exact_keyword","official/run_same_object.py","fresh_endpoint_audits=4",1);
 needText("endpoints/report_exact_count","official/run_same_object.py","'fresh_endpoint_audits': 4",1);
 needText("endpoints/coordinator_consumes_count","run_first_compile.py","official['fresh_endpoint_audits'] == 4",1);
 check("limits/plan_stage_seconds",[plan.first_timeout_seconds,plan.official_timeout_per_step],[60,60]);
 check("limits/contract_stage_seconds",[ct.compiler_timeout_seconds,ct.official_timeout_per_step],[60,60]);
 check("limits/memory_threads_stack",[plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[8589934592,1,262144,true]);
 needText("limits/harness_fixed_seconds","compile_source/harness/compile_new_module.py","if not args.seconds==60:",1);
 needText("limits/harness_stack_default","compile_source/harness/compile_new_module.py","default=262144",1);
 needText("limits/helper_process_timeout","official/replay_owned_module.py","timeout=60",1);
 needText("limits/helper_receipt_timeout","official/replay_owned_module.py","'timeout_per_step':60",1);
 needText("limits/wrapper_receipt_timeout","official/run_same_object.py","rec['timeout_per_step'] == 60",1);
 needText("limits/coordinator_compile_timeout","run_first_compile.py","STATE / 'compile_helper.log', 120",1);
 needText("limits/coordinator_official_outer_timeout","run_first_compile.py","STATE / 'official_wrapper.log', 180",1);
 needText("harness/exact_execution_inputs_digest","compile_source/harness/compile_new_module.py",F["compile_source/harness/execution_inputs.json"].pin.sha256,1);
 needText("installer/exact_compile_contract_digest","install_new_source.py",F["compile_source/first_compile_contract.json"].pin.sha256,1);
 needText("coordinator/exact_plan_digest","run_first_compile.py",F["plan.json"].pin.sha256,1);
 needText("official/exact_helper_digest","official/run_same_object.py",F["official/replay_owned_module.py"].pin.sha256,1);
 for(const path of ["run_first_compile.py","restore_inputs.py"]) {
  const widths=[...F[path].raw.matchAll(/\[0-9a-f\]\{(\d+)\}/g)].map(x=>Number(x[1]));
  check(path+"/identifier_widths_retained",widths,[...dc[path].raw.matchAll(/\[0-9a-f\]\{(\d+)\}/g)].map(x=>Number(x[1])));
 }
 for(const rootPath of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])check("bootstrap/dual_alias/"+rootPath,F[rootPath].pin,F["helpers/"+rootPath].pin);
 check("workflow/current_branch",F["workflow.yml.draft"].raw.includes("branches: ["+cfg.branch+"]"),true);
 check("workflow/current_source_prefix",F["workflow.yml.draft"].raw.includes(cfg.source_prefix),true);
 check("workflow/no_job_level_runner_temp",F["workflow.yml.draft"].raw.includes("runner.temp"),false);
 const roles=get("owned_decoder/role_projection.json"),decContract=get("owned_decoder/binding_contract.json"),stdout=get("stdout_export_contract.json"),intake=get("original_intake_contract.json");
 check("decoder/current_function",decContract.function_name,cfg.decoder_function);
 check("decoder/all_ordered_roles",roles.roles.map(r=>r.role),decContract.roles.map(r=>r.role));
 check("decoder/producer_role_order",stdout.roles.map(r=>r.role),decContract.roles.map(r=>r.role));
 check("decoder/role_count",[roles.roles.length,decContract.role_count,stdout.role_count,intake.role_count],[37,37,37,37]);
 for(const r of roles.roles){
  needText("decoder/selection/"+r.role,"owned_decoder/decode_owned_original.js","['"+r.role+"',"+r.javascript_expression+"]",1);
  needText("producer/selection/"+r.role,"print_retained_diagnostics.py","'"+r.role+"'",1);
 }
 check("decoder/bounds",[decContract.maximum_file_bytes,decContract.maximum_total_bytes,decContract.chunk_bytes,decContract.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
 check("decoder/current_source_pin",decContract.decoder,{path:"owned_decoder/decode_owned_original.js",...F["owned_decoder/decode_owned_original.js"].pin});
 check("decoder/current_producer_pin",decContract.producer,{path:"print_retained_diagnostics.py",...F["print_retained_diagnostics.py"].pin});
 const oldDec=dc["owned_decoder/decode_owned_original.js"].raw,newDec=F["owned_decoder/decode_owned_original.js"].raw,spans=[];
 const markers=[
 ["sha256Bytes","function sha256Bytes","function decode"],
 ["encode","  function encode(bytes) {","  function decode(value) {"],
 ["decode","  function decode(value) {","  const ROOT="],
 ["sameObject","  function sameObject(a,b) {","  function header(v)"],
 ["header","  function header(v)","  const files={}"],
 ["whole_UTF8_gate","  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet="]];
 for(const [name,startMark,endMark]of markers){
  const a=oldDec.indexOf(startMark),b=oldDec.indexOf(endMark,a+1),c=newDec.indexOf(startMark),d=newDec.indexOf(endMark,c+1);
  if(a<0||b<a||c<0||d<c)throw Error("Missing static decoder span "+name);
  const before=oldDec.slice(a,b),after=newDec.slice(c,d);
  check("decoder/unchanged_span/"+name,before,after);
  spans.push({name,donor_offset:a,current_offset:c,...h.pinText(after),byte_identical:before===after});
 }
 check("decoder/whole_UTF8_gate_bytes",spans.find(s=>s.name==="whole_UTF8_gate").bytes,566);
 check("intake/budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
 check("intake/two_header_contract",[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])check("decoder/unbound/"+key,decContract[key],null);
 check("dispatch/field_count",get("activation_dispatch_contract.json").bindings.length,27);
 for(const row of get("activation_dispatch_contract.json").bindings){if(row.path==="source_manifest.json")check("dispatch/self_hash_excluded",row.identity,null);else check("dispatch/current/"+row.field,row.identity,F[row.path].pin);}
 check("dispatch/named_source_digest",get("metadata/named_dispatch_fields.json").source_sha256,F["run_first_compile.py"].pin.sha256);
 return {schema:"p196.fresh_symbol.current_source_data_checks.v1",status:checks.some(x=>x.status==="FAIL")?"CURRENT_METADATA_FINDING":"PASS_CURRENT_SOURCE_DATA_COMPARISONS",checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,derivations,decoder_spans:spans,source_or_decoder_evaluations:0,compiler_calls:0,old_validators_replayed:0};
}