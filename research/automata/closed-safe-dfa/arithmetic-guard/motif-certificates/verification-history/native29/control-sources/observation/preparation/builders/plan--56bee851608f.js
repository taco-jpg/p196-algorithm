/* Pure plan construction only; no observer, compiler, provider, endpoint, publication or ref execution. */
function makeNative29ObserverPlan(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const require=(ok,message)=>{if(!ok)throw Error(message);};
 for(const key of ["prior_observer","prior_plan","manifest","controller","workflow","actual173","current1099","adoption28","ratification28","observer_receipt28","adopter_receipt28","observation28","authority_readback"]){
  const w=d[key];require(w&&typeof w.raw==="string"&&H.equal(H.textPin(w.raw),w.pin),"Whole immutable input "+key);
  if(w.data!==undefined)require(H.equal(JSON.parse(w.raw),w.data),"Exact JSON input "+key);
 }
 const old=d.prior_plan.data,m=d.manifest.data,a=d.adoption28.data,r=d.ratification28.data,o=d.observation28.data;
 require(m.schema==="P196_FINITE196_NATIVE29_MANIFEST_V1","Current manifest identity");
 require(H.equal(m.counts,{copied_providers:173,copied_object_bytes:90506944,new_sources:10,source_bytes:146674,drivers:10,driver_bytes:24466,public_types:32,ordered_audits:32}),"Frozen counts");
 require(H.equal(m.baseline.actual173,d.actual173.pin)&&H.equal(m.baseline.current1099,d.current1099.pin)&&H.equal(m.baseline.native28_adoption,d.adoption28.pin)&&H.equal(m.baseline.native28_ratification,d.ratification28.pin),"Exact actual authority");
 require(o.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES"&&o.comparisons===817&&o.findings.length===0,"Prior completed actual observation");
 require(a.source_and_type_admissions.length===2&&a.consumed.length===6&&a.rejected_sources.length===4&&a.uninvoked.length===0&&a.unresolved_sources.length===0&&a.no_source_entry.length===0,"Exact actual prior partition");
 require(H.equal(r.adoption,d.adoption28.pin)&&H.equal(r.providers,d.actual173.pin)&&H.equal(r.current,d.current1099.pin),"Root-ratified authority");
 const providers=d.actual173.data.providers.map(p=>({module:p.module,source:p.source,object:p.object,imports:p.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in p).map(k=>[k,p[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 require(providers.length===173&&providers.reduce((n,p)=>n+p.object.bytes,0)===90506944,"Exact provider scope");
 require(H.equal(providers.slice(0,171),old.expected_restore.providers),"First171 restore projections literal");
 const p=clone(old);
 p.schema="P196_FINITE196_NATIVE29_OBSERVER_PLAN_V1";
 p.status="PREPARATORY_EXACT_CONTROLS_ACTUAL_ORIGIN_UNASSIGNED";
 p.workflow_path=m.workflow_path;p.checkpoint_root=m.checkpoint_root;
 p.frozen={controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,control_peer:null,release:null,activation:null};
 p.original_activation={schema:"P196_FINITE196_NATIVE29_ACTIVATION_V1",status:"ROOT_ACTIVATED_FIXED_FRESH_SOURCES",controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,stage_commit:null,peer:null,release:null,automatic_retry_allowed:false,source_count:10,full_public_type_count:32,ordered_audit_count:32,prior_provider_compiler_invocations_authorized:0};
 p.expected_run={id:null,head:null,stage:null,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy173 exact existing objects and verify frozen fresh Lean sources",job_id:null};
 p.counts=clone(m.counts);p.excluded_source_count=1099;p.limits=clone(m.limits);p.baseline=clone(m.baseline);p.targets=clone(m.build_order);
 p.expected_inputs_verified={manifest:d.manifest.pin,baseline:clone(m.baseline),verified:m.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:clone(m.counts),excluded_source_count:1099,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0};
 p.expected_restore={authority:clone(m.baseline),providers,provider_count:173,object_bytes:90506944,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0};
 p.input_contract.schema="P196_FINITE196_NATIVE29_OBSERVER_INPUT_V1";
 p.input_contract.custody_schema="P196_FINITE196_NATIVE29_ROOT_CUSTODY_V1";
 p.official_sdk_modules=clone(m.official_sdk_modules);
 const h=p.prior_actual_authority;
 h.prior_native27_observer_execution={actual_observer_invocations:old.prior_actual_authority.actual_observer_invocations,complete_results:old.prior_actual_authority.complete_results,original_job_log_requests:old.prior_actual_authority.original_job_log_requests};
 h.prior_native27_ratification=old.prior_actual_authority.ratification;
 h.adoption=d.adoption28.pin;h.observer=d.prior_observer.pin;h.observer_plan=d.prior_plan.pin;h.observation=d.observation28.pin;h.comparisons=o.comparisons;h.findings=o.findings.length;h.ratification=d.ratification28.pin;
 h.actual_observer_invocations=r.execution.actual_observer_invocations;h.complete_results=r.execution.complete_observer_results;h.original_job_log_requests=r.execution.original_log_requests;
 h.source_and_type_admissions=a.source_and_type_admissions.length;h.consumed=a.consumed.length;h.rejected_sources=clone(a.rejected_sources);h.uninvoked=clone(a.uninvoked);h.unresolved_sources=clone(a.unresolved_sources);h.no_source_entry=clone(a.no_source_entry);
 h.native28_publication_history={publisher_invocations:r.execution.publisher_invocations,actual_native_activations:r.execution.actual_native_activations,ratification:d.ratification28.pin,origin:clone(r.origin)};
 h.native28_data_adopter_history={actual_adopter_invocations:r.execution.actual_adopter_invocations,complete_adopter_results:r.execution.complete_adopter_results,distinct_adopter_results:r.execution.distinct_adopter_results,receipt:d.adopter_receipt28.pin};
 h.native28_actual_observer_receipt=d.observer_receipt28.pin;
 p.qualification="Prepare-only Native29 observer for ten fixed source/type tuples, thirty-two complete types and thirty-two ordered audits, exact actual173 restoration and current1099. Root-adopted Native28 has two admissions, six consumed identities, four source rejections and zero uninvoked identities. First171 restoration rows, earlier execution histories, Native24 data evaluations2/completions2/distinct-result1, separate Native25 zero-entry/no-adoption history and held BaseSafety distinct source/type origins remain literal. The original_activation object describes the required future record shape only; its null origin fields assert no activation. Root must bind the actual control peer, release, activation, run, job, head, stage and stage readback before use. Complete source/type/object/axiom and complete/partial/blocked/unknown/zero-entry gates remain literal under namespace and plan-identity substitutions. No current outcome or admission is asserted; Root alone invokes the awaited observer.";
 p.execution={actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0};
 p.unbound_fields=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback"];
 p.root_stage_readback=null;
 require(H.equal(p.expected_runtime,old.expected_runtime)&&H.equal(p.allowed_axioms,old.allowed_axioms)&&H.equal(p.original_hash_utf8_helpers,old.original_hash_utf8_helpers),"Literal runtime and axiom helpers");
 require(H.equal(p.historical_native11_pre_entry,old.historical_native11_pre_entry)&&H.equal(p.held_base_safety_actual_authority,old.held_base_safety_actual_authority),"Literal distinct historical origins");
 return p;
}
