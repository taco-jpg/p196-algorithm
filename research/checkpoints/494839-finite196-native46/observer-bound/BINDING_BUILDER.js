/* Pure binding procedure. No observer, native, endpoint or adopter invocation. */
function bindFinite196Native46Observer(I,H){
 const d=I.documents,eq=H.equal,copy=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const need=(v,n)=>{if(!v)throw Error("Native46 binding: "+n);};
 for(const [n,w]of Object.entries(d))need(w&&typeof w.raw==="string"&&eq(H.textPin(w.raw),w.pin),"whole input "+n);
 const get=n=>JSON.parse(d[n].raw),u=get("unbound_plan"),p=copy(u),input=get("input"),m=get("manifest");
 need(u.status==="UNBOUND_PENDING_ACTUAL_NATIVE_ORIGIN_AND_ORIGINAL_CUSTODY","genuine unbound preparation");
 need(input.schema==="P196_FINITE196_NATIVE46_OBSERVER_INPUT_V1"&&eq(Object.keys(input.documents).sort(),["activation","custody","inventory","jobs","result","run"]),"six complete roles");
 const v={},refs={};for(const [n,w]of Object.entries(input.documents)){need(eq(H.textPin(w.raw),w.pin),"whole original "+n);v[n]=JSON.parse(w.raw);refs[n]=w.pin;}
 const {run,jobs,result,inventory,activation,custody}=v,job=jobs.jobs?.[0];
 const origin={run_id:53320676886,job_id:165128483469,head:"b9d5730a985c02c8d3a0acd4db21a72348d78b5d",stage:"7d3a9ca3718d099c9377ef0d3e535b40a6e6f5e3",attempt:1,run_number:1};
 need(jobs.jobs?.length===1&&run.status==="completed"&&job.status==="completed","sole terminal job");
 need(eq([run.id,job.id,job.run_id,run.head_sha,run.run_attempt,run.run_number],[origin.run_id,origin.job_id,origin.run_id,origin.head,1,1]),"actual Root origin");
 need(eq([run.path,run.repository?.full_name,run.head_branch,run.event],[m.workflow_path,m.repository,"main","push"]),"frozen original route");
 need(eq(refs.activation,d.activation.pin)&&eq(activation,get("activation"))&&activation.stage_commit===origin.stage,"actual published activation");
 for(const k of ["controller","manifest","workflow"])need(eq(activation[k],p.frozen[k]),"frozen control "+k);
 const peer=get("control_peer"),release=get("release"),pe=get("publisher_entry"),pub=get("publisher_result"),sr=get("stage_readback");
 need(eq(activation.peer,d.control_peer.pin)&&eq(activation.release,d.release.pin),"peer/release pins");
 need(peer.status==="CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL"&&eq(peer.findings,[]),"executable peer token");
 for(const k of ["controller","manifest","workflow"])need(eq(peer.subject[k],p.frozen[k])&&eq(release[k],p.frozen[k])&&eq(pe[k],p.frozen[k]),"whole consumer subject "+k);
 need(release.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&eq(release.peer,d.control_peer.pin)&&eq(pe.peer,d.control_peer.pin)&&eq(pe.release,d.release.pin),"flat release");
 need(pub.commit===origin.head&&pub.parent===origin.stage&&eq(pub.activation,refs.activation)&&pub.checks===6&&pub.ref.success===true,"actual publication");
 need(eq(pe.stage_readback,d.stage_readback.pin)&&pe.stage.commit===sr.commit&&sr.status==="ALL_PATHS_MATCH"&&sr.mismatches===0,"distinct prepared checkpoint");
 need(custody.schema==="P196_ROOT_NATIVE46_ORIGINAL_CUSTODY_V1"&&custody.status==="COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"&&eq(custody.origin,origin)&&eq(custody.findings,[]),"direct actual custody");
 for(const k of ["run","jobs","result","inventory"])need(eq(custody[k],refs[k]),"custody "+k);
 need(eq(custody.activation_published,refs.activation)&&custody.activation_values_equal===true,"published/saved activation equality");
 need(eq(custody.member_readback,d.member_readback.pin)&&eq(custody.physical_readback,d.physical_readback.pin),"whole-body physical custody");
 need(custody.current_members===inventory.files.length&&custody.current_bytes===inventory.total_bytes&&custody.original_log_requests===1,"actual member/log counts");
 need(result.run_id===origin.run_id&&result.head===origin.head&&eq(result.inventory,refs.inventory)&&result.raw_tree===inventory.raw_tree,"exact result origin");
 const gate=get("gate_result"),gr=get("gate_receipt"),ge=get("gate_envelope"),g=gate.cases?.[0];
 need(gate.status==="PASS_COMPLETE_PINNED_VALIDATION"&&eq(gate.findings,[])&&gate.cases.length===1,"actual data gate");
 need(g.name==="fresh_native46_full_validation"&&eq(g.controller,p.frozen.controller)&&eq(g.manifest,p.frozen.manifest)&&g.actual_outcome==="RETURNED"&&g.matches_expected===true,"same executed validation inputs");
 need(g.require_evaluations===8405&&g.validate_inputs_distinct_require_sites===2959&&eq(g.validate_inputs_unvisited_require_sites,[])&&eq(g.require_failures,[])&&eq(g.api_adapter_attempts,[])&&eq(g.inputs_verified,p.expected_inputs_verified),"whole current predicate coverage");
 need(gr.status==="ACTUAL_COMPLETE_DATA_VALIDATION_PASSED"&&eq(gr.original_result,d.gate_result.pin)&&eq(gr.original_envelope,d.gate_envelope.pin)&&eq(gr.findings,[])&&gr.original_log_requests===1&&gr.root_checks.length===25&&gr.root_checks.every(r=>r.ok===true),"actual gate receipt");
 need(eq(ge.result,d.gate_result.pin)&&ge.exit_code===0&&eq(ge.checker,gr.checker)&&eq(ge.input,gr.input),"actual gate envelope");
 need(eq(release.data_validation_receipt,d.gate_receipt.pin)&&eq(release.data_validation_result,d.gate_result.pin)&&eq(pe.actual_data_receipt,d.gate_receipt.pin),"release data chain");
 p.status="BOUND_ORIGINAL_CURRENT_EVIDENCE_PENDING_ROOT_OBSERVER_ENTRY";
 p.frozen={...p.frozen,control_peer:d.control_peer.pin,release:d.release.pin,activation:refs.activation};p.original_activation=copy(activation);
 p.expected_run={id:origin.run_id,head:origin.head,stage:origin.stage,attempt:1,run_number:1,job_name:u.expected_run.job_name,source_step:u.expected_run.source_step,job_id:origin.job_id};
 p.unbound_fields=[];p.root_stage_readback=d.stage_readback.pin;
 p.current_publication_history={schema:"P196_NATIVE46_ACTUAL_PUBLICATION_HISTORY_V1",status:"ACTUAL_SINGLE_PUBLICATION_COMPLETE",publisher:d.publisher.pin,entry:d.publisher_entry.pin,result:d.publisher_result.pin,separate_publisher_receipt:null,separate_receipt_qualification:"Exact Root entry/result retained; no additional receipt inferred.",stage:origin.stage,stage_readback:d.stage_readback.pin,prepared_checkpoint:copy(pe.stage),actual_parent_equals_prepared_checkpoint:origin.stage===pe.stage.commit,actual_parent_qualification:"The retained publisher checked all five exact files and current peer/release predicates at its actual parent before CAS. The earlier physical checkpoint is a distinct prepared record.",head:origin.head,activation:refs.activation,publisher_invocations:1,native_activations:1,automatic_retry:false};
 p.complete_validation_preflight={status:"ACTUAL_COMPLETE_NATIVE46_DATA_VALIDATION_PASS",checker:gr.checker,input:gr.input,workflow:gr.workflow,interface:u.complete_validation_preflight.interface,result:d.gate_result.pin,receipt:d.gate_receipt.pin,envelope:d.gate_envelope.pin,origin:copy(gr.origin),actual_invocations:1,documents:634,bytes:93438409,require_evaluations:8405,predicate_sites:2959,failed:0,unvisited:0,cache_misses:0,ast_controls:{positive:4,negative:12},complete_controller_AST_parse:true,selected_function_compile_without_module_execution:true,complete_controller_compile_by_this_data_gate:false,controller_main_invocations:0,Lean_invocations:0,not_the_current_native_origin:true,original_log_requests:1};
 p.syntax_only_preflight={...p.syntax_only_preflight,current_native_execution_not_yet_observed:false,original_job:refs.jobs,original_result:refs.result,qualification:"The exact workflow requires full-controller AST/compile before entry. Terminal original records are joined without another syntax/proof invocation."};
 p.current_original_evidence={custody:refs.custody,custody_record:copy(custody),whole_member_readback:d.member_readback.pin,physical_checkpoint:copy(custody.physical_checkpoint),physical_readback:d.physical_readback.pin,activation_saved:custody.activation_saved,run:refs.run,jobs:refs.jobs,result:refs.result,inventory:refs.inventory,activation_published:refs.activation,original_log:custody.original_log,original_log_requests:1,log_entry:custody.log_entry,current_member_count:inventory.files.length,current_bytes:inventory.total_bytes};
 p.current_origin_binding={origin,documents:copy(refs),input:d.input.pin,actual_root_custody:refs.custody,whole_member_readback:d.member_readback.pin,original_endpoint_requests_by_preparer:0,actual_observer_invocations_by_preparer:0};
 p.activation_consumer_preflight={...p.activation_consumer_preflight,status:"EXACT_CONSUMER_REUSE_WITH_ACTUAL_SINGLE_PUBLICATION",reuse:d.consumer_reuse.pin,peer:d.control_peer.pin,release:d.release.pin,actual_publisher_entry:d.publisher_entry.pin,actual_publisher_result:d.publisher_result.pin,new_actual_consumer_jobs:0};
 p.prepared_control_review={...p.prepared_control_review,peer:d.control_peer.pin,release:d.release.pin,actual_native_origin:origin};
 p.historical_native46_unbound_observer_preparation={source:d.unbound_source.pin,plan:d.unbound_plan.pin,interface:d.unbound_interface.pin,status:u.status,execution:copy(u.execution),actual_evidence_unbound:true};
 p.qualification="Exact actual Native46 evidence bound for Root's sole observer entry. Frozen225 authority, nine complete source/type targets and every object/axiom/runtime/partial gate remain literal; this binding does not infer an admission or successful outcome.";
 const planRaw=json(p),planPin=H.textPin(planRaw),before=d.unbound_source.raw,oldLiteral="const EXPECTED_PLAN="+JSON.stringify(d.unbound_plan.pin)+";",newLiteral="const EXPECTED_PLAN="+JSON.stringify(planPin)+";";
 need(before.split(oldLiteral).length===2,"one expected-plan literal");const offset=before.indexOf(oldLiteral),source=before.slice(0,offset)+newLiteral+before.slice(offset+oldLiteral.length);
 const fields=[];for(const key of [...new Set([...Object.keys(u),...Object.keys(p)])]){const bp=Object.hasOwn(u,key),ap=Object.hasOwn(p,key);if(bp!==ap||!eq(u[key],p[key]))fields.push({key,before_present:bp,before:bp?u[key]:null,after_present:ap,after:ap?p[key]:null});}
 return{plan:p,plan_raw:planRaw,source,source_inverse:{schema:"P196_NATIVE46_BOUND_OBSERVER_SOURCE_INVERSE_V1",before:d.unbound_source.pin,after:H.textPin(source),offset_utf16:offset,before_text:oldLiteral,after_text:newLiteral,only_expected_plan_changed:true},plan_inverse:{schema:"P196_NATIVE46_BOUND_OBSERVER_PLAN_INVERSE_V1",before:d.unbound_plan.pin,after:planPin,before_key_order:Object.keys(u),after_key_order:Object.keys(p),fields},actual_observer_invocations:0};
}
