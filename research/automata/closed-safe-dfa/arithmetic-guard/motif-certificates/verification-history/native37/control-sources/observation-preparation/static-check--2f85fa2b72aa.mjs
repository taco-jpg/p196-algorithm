function checkNative37ObserverPreparation(d,H){
 const checks=[],eq=(a,b)=>H.equal(a,b),ok=(v,m)=>{checks.push({name:m,pass:!!v});if(!v)throw Error(m);};
 for(const[k,w]of Object.entries(d))if(w?.pin&&typeof w.raw==="string")ok(eq(H.textPin(w.raw),w.pin),"Whole current input "+k);
 const m=d.manifest.data,p=d.plan.data,old=d.prior_plan36.data;
 const gen=new Function(d.plan_builder.raw+";return buildNative37ObserverPreparation;")()(d,H);
 ok(gen.raw===d.plan.raw,"Exact complete plan builder reproduction");
 const src=new Function(d.source_builder.raw+";return deriveNative37ObserverSource;")()(d.prior_source36,d.plan,H);
 ok(src.source===d.source.raw,"Exact complete source builder reproduction");
 ok(eq(src.inverse,d.source_inverse.data)&&eq(gen.inverse,d.plan_inverse.data),"Complete current inverses exact");
 let back=d.source.raw;
 for(const e of [...d.source_inverse.data.ordered_edits].reverse()){ok(back.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Exact observer inverse region "+e.label);back=back.slice(0,e.at_utf16)+e.before+back.slice(e.at_utf16+e.after.length);}
 ok(back===d.prior_source36.raw,"Complete source inverse restores unentered36 preparation");
 ok(d.plan_inverse.data.before_utf8===d.prior_plan36.raw&&d.plan_inverse.data.after_utf8===d.plan.raw,"Whole plan inverse preserves both full texts");
 const normalized=(s,n)=>s.replace(new RegExp("Native"+n+"(?![0-9])","g"),"NativeX").replace(new RegExp("native"+n+"(?![0-9])","g"),"nativeX").replace(new RegExp("NATIVE"+n+"(?![0-9])","g"),"NATIVEX").replace(/^const EXPECTED_PLAN=.+$/m,"const EXPECTED_PLAN=EXACT_BOUND_PLAN;");
 ok(normalized(d.actual_observer34.raw,34)===normalized(d.source.raw,37),"All command, byte, source/type, object, axiom and partition predicates literal from actual valid34");
 const runtimeLines=s=>s.split("\n").filter(x=>x.includes('const suffix="/native'));
 ok(eq(runtimeLines(d.source.raw),runtimeLines(d.actual_observer34.raw))&&runtimeLines(d.source.raw).length===1&&runtimeLines(d.source.raw)[0].includes("native311-runtime-"),"Numeric runtime protocol is exactly native311");
 ok(d.source.raw.includes("observeFinite196Native37")&&d.source.raw.includes(JSON.stringify(d.plan.pin)),"Exact fresh entry point and immutable plan");
 ok(p.schema==="P196_FINITE196_NATIVE37_OBSERVER_PLAN_V1"&&p.status==="UNBOUND_PREPARATION_ONLY_ACTUAL_NATIVE37_ORIGIN_UNASSIGNED","Truthful unbound schema/status");
 ok(eq(p.frozen,{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,control_peer:null,release:null,activation:null}),"Frozen controls exact; Root actual fields unassigned");
 for(const path of ["id","job_id","head","stage"])ok(p.expected_run[path]===null,"No invented original "+path);
 ok(p.expected_run.attempt===1&&p.expected_run.run_number===1,"One original run/attempt only");
 ok(p.root_stage_readback===null&&p.original_activation.stage_commit===null&&p.original_activation.peer===null&&p.original_activation.release===null,"No invented original activation or physical-stage evidence");
 ok(p.current_publication_history.publisher_invocations===null&&p.current_publication_history.actual_native_activations===null&&p.current_publication_history.activation_receipt===null,"No invented actual publication counters or receipt");
 ok(eq(p.counts,m.counts)&&eq(p.targets,m.build_order)&&p.targets.length===9,"Same complete frozen nine subject tuples");
 ok(p.excluded_source_count===1130&&eq(p.limits,m.limits)&&eq(p.allowed_axioms,old.allowed_axioms),"Actual1130, budgets and axiom allowlist literal");
 ok(eq(p.baseline,m.baseline)&&eq(p.expected_inputs_verified.baseline,m.baseline)&&eq(p.expected_restore.authority,m.baseline),"All current baseline consumers bind exact corrected manifest");
 ok(eq(p.baseline.native34_observer,d.actual_observer34.pin),"Current34 observer field names source, not result");
 ok(eq(p.expected_inputs_verified.verified,m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer}))),"All nine exact source/type/API/peer verification outputs");
 ok(eq(p.expected_restore.providers,old.expected_restore.providers)&&p.expected_restore.providers.length===195,"Complete195 restoration retained");
 const providers=d.actual195.data.providers;
 for(let i=0;i<providers.length;i++){
  const q=providers[i],want={module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(q,k)).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};
  ok(eq(p.expected_restore.providers[i],want),"Exact existing provider restoration projection "+i+" "+q.module);
 }
 ok(p.expected_restore.object_bytes===105690600&&p.expected_restore.provider_count===195,"Exact existing object cardinality and bytes");
 ok(Object.keys(old.prior_actual_authority).every(k=>eq(old.prior_actual_authority[k],p.prior_actual_authority[k])),"Every older actual authority/history field remains literal");
 ok(eq(p.prior_actual_authority.native36_zero_entry_history,{closure:d.zero36.pin,history:d.zero36.data,new_adoption_created:false,observer_invoked:false,adopter_invoked:false}),"Separate complete zero36 history; no invented observation/adoption");
 ok(eq(p.syntax_only_preflight,old.syntax_only_preflight),"Historical real syntax-only gate retained separately");
 ok(eq(p.complete_validation_preflight.result,d.validation_result.pin)&&eq(p.complete_validation_preflight.receipt,d.validation_receipt.pin)&&p.complete_validation_preflight.not_the_current_native_origin===true,"Real three-case data gate is not the Native37 original origin");
 ok(p.complete_validation_preflight.actual_helper_invocations===1&&p.complete_validation_preflight.extracted_validate_inputs_invocations===3&&p.complete_validation_preflight.original_gate_log_requests===1,"Exact separate real data-only execution accounting");
 ok(p.complete_validation_preflight.final_predicate_sites===283&&p.complete_validation_preflight.final_require_evaluations===1883&&p.complete_validation_preflight.failed_or_unvisited_sites===0,"Actual complete final37 predicate evidence");
 ok(eq(p.input_contract.documents,old.input_contract.documents)&&p.input_contract.readMember===old.input_contract.readMember&&p.input_contract.document_shape===old.input_contract.document_shape,"Original complete current-member reader interface literal");
 ok(p.input_contract.schema==="P196_FINITE196_NATIVE37_OBSERVER_INPUT_V1"&&p.input_contract.custody_schema==="P196_FINITE196_NATIVE37_ROOT_CUSTODY_V1","Fresh current reader schema identifiers");
 ok(eq(p.execution,old.execution)&&Object.values(p.execution).every(x=>x===0),"No actual observer/native/provider/endpoint calls by preparation");
 new Function(d.source.raw);
 return{schema:"P196_NATIVE37_OBSERVER_PREPARATION_CHECKS_V1",status:"CLOSED_UNBOUND_PREPARATION_ONLY",comparisons:checks.length,findings:[],checks,source:d.source.pin,plan:d.plan.pin,execution:{observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,publisher:0,refs:0}};
}
