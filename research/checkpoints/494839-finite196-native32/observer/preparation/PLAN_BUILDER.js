/* Pure plan construction only; no observer, compiler, provider, endpoint, publication or ref execution. */
function makeNative32ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const require=(ok,message)=>{if(!ok)throw Error(message);};
 for(const key of ["prior_observer","prior_plan","manifest","controller","workflow","actual189","current1119","adoption31","ratification31","observer_receipt31","adopter_receipt31","observation31","authority_readback"]){
  const w=d[key];require(w&&typeof w.raw==="string"&&H.equal(H.textPin(w.raw),w.pin),"Whole immutable input "+key);
  if(w.data!==undefined)require(H.equal(JSON.parse(w.raw),w.data),"Exact JSON input "+key);
 }
 const old=d.prior_plan.data,m=d.manifest.data,a=d.adoption31.data,r=d.ratification31.data,o=d.observation31.data;
 require(m.schema==="P196_FINITE196_NATIVE32_MANIFEST_V1","Current manifest identity");
 require(H.equal(m.counts,{copied_providers:189,copied_object_bytes:102209184,new_sources:6,source_bytes:95674,drivers:6,driver_bytes:14506,public_types:15,ordered_audits:15}),"Frozen counts");
 require(H.equal(m.baseline.actual189,d.actual189.pin)&&H.equal(m.baseline.current1119,d.current1119.pin)&&H.equal(m.baseline.native31_adoption,d.adoption31.pin)&&H.equal(m.baseline.native31_ratification,d.ratification31.pin),"Exact actual authority");
 require(o.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES"&&o.comparisons===915&&o.findings.length===0,"Prior completed actual observation");
 require(a.source_and_type_admissions.length===4&&a.consumed.length===5&&a.rejected_sources.length===1&&a.uninvoked.length===0&&a.unresolved_sources.length===0&&a.no_source_entry.length===0,"Exact actual prior partition");
 require(H.equal(r.adoption,d.adoption31.pin)&&H.equal(r.providers,d.actual189.pin)&&H.equal(r.current,d.current1119.pin),"Root-ratified authority");
 require(H.equal(a.observer,d.prior_observer.pin)&&H.equal(a.observer_plan,d.prior_plan.pin)&&H.equal(a.observer_result,d.observation31.pin),"Exact adopted observer source and plan");
 require(H.equal(r.current_publication_history,a.current_native31_publication_history),"Exact complete prior publication history");
 const providers=d.actual189.data.providers.map(p=>({module:p.module,source:p.source,object:p.object,imports:p.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in p).map(k=>[k,p[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 require(providers.length===189&&providers.reduce((n,p)=>n+p.object.bytes,0)===102209184,"Exact provider scope");
 require(H.equal(providers.slice(0,185),old.expected_restore.providers),"First185 restore projections literal");
 const p=clone(old);
 p.schema="P196_FINITE196_NATIVE32_OBSERVER_PLAN_V1";
 p.status="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED";
 p.workflow_path=m.workflow_path;p.checkpoint_root=m.checkpoint_root;
 p.frozen={controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,control_peer:null,release:null,activation:null};
 p.original_activation={schema:"P196_FINITE196_NATIVE32_ACTIVATION_V1",status:"ROOT_ACTIVATED_FIXED_FRESH_SOURCES",controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,stage_commit:null,peer:null,release:null,automatic_retry_allowed:false,source_count:6,full_public_type_count:15,ordered_audit_count:15,prior_provider_compiler_invocations_authorized:0};
 p.expected_run={id:null,head:null,stage:null,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy189 exact existing objects and verify frozen fresh Lean sources",job_id:null};
 p.counts=clone(m.counts);p.excluded_source_count=1119;p.limits=clone(m.limits);p.baseline=clone(m.baseline);p.targets=clone(m.build_order);
 p.expected_inputs_verified={manifest:d.manifest.pin,baseline:clone(m.baseline),verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:clone(m.counts),excluded_source_count:1119,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0};
 p.expected_restore={authority:clone(m.baseline),providers,provider_count:189,object_bytes:102209184,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0};
 p.input_contract.schema="P196_FINITE196_NATIVE32_OBSERVER_INPUT_V1";
 p.input_contract.custody_schema="P196_FINITE196_NATIVE32_ROOT_CUSTODY_V1";
 p.official_sdk_modules=clone(m.official_sdk_modules);
 const h=p.prior_actual_authority;
 h.prior_native30_observer_execution={actual_observer_invocations:old.prior_actual_authority.actual_observer_invocations,complete_results:old.prior_actual_authority.complete_results,original_job_log_requests:old.prior_actual_authority.original_job_log_requests};
 h.prior_native30_ratification=old.prior_actual_authority.ratification;
 h.adoption=d.adoption31.pin;h.observer=d.prior_observer.pin;h.observer_plan=d.prior_plan.pin;h.observation=d.observation31.pin;h.comparisons=o.comparisons;h.findings=o.findings.length;h.ratification=d.ratification31.pin;
 h.actual_observer_invocations=r.execution.actual_observer_invocations;h.complete_results=r.execution.complete_observer_results;h.original_job_log_requests=r.execution.original_log_requests;
 h.source_and_type_admissions=a.source_and_type_admissions.length;h.consumed=a.consumed.length;h.rejected_sources=clone(a.rejected_sources);h.uninvoked=clone(a.uninvoked);h.unresolved_sources=clone(a.unresolved_sources);h.no_source_entry=clone(a.no_source_entry);
 h.native31_publication_history=clone(r.current_publication_history);
 h.native31_ratification=d.ratification31.pin;
 h.native31_closed_routes=clone(a.closed_original_routes);
 h.native31_data_adopter_history={actual_adopter_invocations:r.execution.actual_adopter_invocations,complete_adopter_results:r.execution.complete_adopter_results,distinct_adopter_results:r.execution.distinct_adopter_results,receipt:d.adopter_receipt31.pin};
 h.native31_actual_observer_receipt=d.observer_receipt31.pin;
 p.qualification="Prepare-only Native32 observer for six fixed source/type tuples, fifteen complete types and fifteen ordered audits, exact actual189 restoration and current1119. Root-adopted Native31 has four admissions, five consumed identities, one source rejection and zero uninvoked sources. First185 restoration projections and every earlier complete execution history remain literal, including Native24 data evaluations2/completions2/distinct-result1, separate Native25 zero-entry/no-adoption history and held BaseSafety distinct source/type origins. Native31 retains one publisher call, one actual native activation and exact complete actual records; older Native30 publisher2/native1 is preserved separately. The original_activation object describes the required future record shape only; null origin and current-publication fields assert no current activation or outcome. Root must bind the actual control peer, release, activation, run, job, head, stage, stage readback and publication history before use. Complete source/type/object/axiom and complete/partial/blocked/unknown/zero-entry gates remain literal under namespace and plan-identity substitutions. Root alone invokes the awaited observer.";

 p.execution={actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0};
 p.unbound_fields=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback"];
 p.root_stage_readback=null;
 p.current_publication_history=null;
 p.unbound_fields.push("current_publication_history");
 require(H.equal(p.expected_runtime,old.expected_runtime)&&H.equal(p.allowed_axioms,old.allowed_axioms)&&H.equal(p.original_hash_utf8_helpers,old.original_hash_utf8_helpers),"Literal runtime and axiom helpers");
 require(H.equal(p.historical_native11_pre_entry,old.historical_native11_pre_entry)&&H.equal(p.held_base_safety_actual_authority,old.held_base_safety_actual_authority),"Literal distinct historical origins");
 return p;
}
