function checkNative17Observer(d,H){
 const checks=[],findings=[];const check=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);};const eq=(l,a,b)=>check(l,H.equal(a,b));
 for(const [k,v] of Object.entries(d.documents))eq("Whole document "+k,H.textPin(v.raw),v.pin);
 const p=d.plan.data,m=d.manifest.data,s=d.schema.data,old=d.oldPlan.data;
 function inverse(label,w,before,after){eq(label+" exact old bytes",w.before_utf8,before);eq(label+" exact new bytes",w.after_utf8,after);eq(label+" old pin",w.before,H.textPin(before));eq(label+" new pin",w.after,H.textPin(after));let f=before;for(const e of w.ordered_edits){check(label+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(label+" complete forward",f,after);let r=after;for(const e of [...w.ordered_edits].reverse()){check(label+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(label+" complete reverse",r,before);}
 inverse("Observer",d.sourceInverse.data,d.oldSource.raw,d.source.raw);
 inverse("Plan",d.planInverse.data,d.oldPlan.raw,d.plan.raw);
 inverse("Schema",d.schemaInverse.data,d.oldSchema.raw,d.schema.raw);
 eq("Exactly eleven source regions",d.sourceInverse.data.ordered_edits.length,11);
 const normalized=d.source.raw.replaceAll("observeFinite196Native17","observeFinite196Native16").replaceAll("P196_FINITE196_NATIVE17_","P196_FINITE196_NATIVE16_").replaceAll("p196-finite196-native17-","p196-finite196-native16-").replace(JSON.stringify(d.plan.pin),JSON.stringify(d.oldPlan.pin));
 eq("Whole source gates literal under identity substitution",normalized,d.oldSource.raw);
 check("Syntax only parses",(()=>{try{new Function(d.source.raw);return true;}catch{return false;}})());
 eq("Plan schema",p.schema,"P196_FINITE196_NATIVE17_OBSERVER_PLAN_V1");eq("Plan status",p.status,"FROZEN_CURRENT_NATIVE17_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");
 eq("Fixed source order",p.targets,m.build_order);eq("Exact baseline",p.baseline,m.baseline);eq("Counts",p.counts,m.counts);
 eq("Frozen counts",p.counts,{copied_providers:143,copied_object_bytes:79250792,new_sources:6,source_bytes:58570,drivers:6,driver_bytes:11493,public_types:20,ordered_audits:16});
 eq("Run identity",p.expected_run,{id:53178751828,head:"74516e4c13fc6442cdc9639e174fdab25a3c22b2",stage:"0dbea87d42f7a2b706ec5f02b6baabe2ea99bd5e",attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy143 exact existing objects and verify frozen fresh Lean sources",job_id:164677375227});
 eq("Actual activation-parent stage",p.expected_run.stage,d.activation.data.stage_commit);eq("Publication checkpoint",d.stage.data.commit,d.publicationCheckpoint);check("Publication and activation parent are explicitly distinct",p.expected_run.stage!==d.stage.data.commit);eq("Stage readback status",d.stage.data.status,"ALL_PATHS_MATCH");eq("Stage readback mismatches",d.stage.data.mismatches,0);eq("Stage readback pin",p.root_stage_readback,d.stage.pin);
 for(const k of ["controller","manifest","workflow"]){eq("Frozen "+k,p.frozen[k],d[k].pin);eq("Root peer "+k,d.peer.data.subject[k],d[k].pin);eq("Flat release "+k,d.release.data[k],d[k].pin);eq("Activation "+k,d.activation.data[k],d[k].pin);}
 eq("Control peer status",d.peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE17_CONTROL");eq("Control peer findings",d.peer.data.findings,[]);eq("Frozen control peer",p.frozen.control_peer,d.peer.pin);eq("Frozen release",p.frozen.release,d.release.pin);eq("Frozen activation",p.frozen.activation,d.activation.pin);eq("Activation semantic content",p.original_activation,d.activation.data);eq("Activation stage",d.activation.data.stage_commit,p.expected_run.stage);eq("Activation peer",d.activation.data.peer,d.peer.pin);eq("Activation release",d.activation.data.release,d.release.pin);
 eq("Inherited resource bounds",p.limits,m.limits);eq("Runtime retained",p.expected_runtime,old.expected_runtime);eq("Runtime archive",p.expected_runtime.archive,m.runtime.archive);eq("Runtime executable",p.expected_runtime.executable,m.runtime.executable);eq("Runtime version",p.expected_runtime.version_from_original,m.runtime.version);eq("SDK modules",p.official_sdk_modules,m.official_sdk_modules);eq("Allowed axioms literal",p.allowed_axioms,old.allowed_axioms);
 eq("Current exclusion count",p.excluded_source_count,d.current.data.count);eq("Exact current1053 pin",p.baseline.current1053,d.current.pin);eq("Exact actual143 pin",p.baseline.actual143,d.providers.pin);eq("No inferred outcome keys",Object.keys(p).filter(k=>/admitted_candidates|source_dispositions|current_partition/.test(k)),[]);
 const projected=d.providers.data.providers.map(q=>({module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in q).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("Exactly143 providers",projected.length,143);eq("First140 copied projections literal",projected.slice(0,140),old.expected_restore.providers);
 for(let i=0;i<projected.length;i++)eq("Exact admitted provider projection "+i,p.expected_restore.providers[i],projected[i]);
 eq("Full restore result",p.expected_restore,{authority:m.baseline,providers:projected,provider_count:143,object_bytes:79250792,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});
 eq("Copied object total",projected.reduce((n,q)=>n+q.object.bytes,0),79250792);
 eq("Full input verification result",p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1053,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i];eq("Target index "+i,t.index,i);eq("Ordered source/type audits "+i,t.audits,t.public_type_audit.audits);eq("Zero structure fields "+i,t.public_type_audit.structure_field_count,0);check("Fresh source identity "+i,!d.current.data.excluded_source_ids.includes(t.source.git_blob));}
 eq("Public type sum",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),20);eq("Audit sum",p.targets.reduce((n,t)=>n+t.audits.length,0),16);
 eq("Historical Native11 literal",p.historical_native11_pre_entry,old.historical_native11_pre_entry);eq("Held separate-origin authority literal",p.held_base_safety_actual_authority,old.held_base_safety_actual_authority);
 eq("Current prior adoption",p.prior_actual_authority.adoption,d.adoption.pin);eq("Prior observer",p.prior_actual_authority.observer,d.oldSource.pin);eq("Prior observer plan",p.prior_actual_authority.observer_plan,d.oldPlan.pin);eq("Prior actual observation",p.prior_actual_authority.observation,d.priorObservation.pin);eq("Prior observation findings",d.priorObservation.data.findings,[]);eq("Prior actual checks",d.priorObservation.data.comparisons,826);
 eq("Schema source",s.source,d.source.pin);eq("Schema plan",s.plan,d.plan.pin);eq("Schema counts",s.counts,p.counts);eq("Schema entry",s.entry_point,"await observeFinite196Native17(planRaw,input,readMember)");eq("Schema run",s.root_custody.run_id,p.expected_run.id);eq("Schema job",s.root_custody.job_id,p.expected_run.job_id);eq("Schema head",s.root_custody.head,p.expected_run.head);
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Inherited schema "+k,s[k],d.oldSchema.data[k]);
 eq("Author invocation boundary",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});
 eq("No remaining origin placeholders",p.unbound_fields,[]);
 eq("Schema dynamic structure counts",s.structure_projection_count_contract.current_order,p.targets.map(t=>t.public_type_audit.structure_field_count));
 eq("Schema current structure source",s.structure_projection_count_contract.source,"exact frozen Native17 manifest");
 for(const k of ["field","expected","other_receipt_fields"])eq("Literal structure gate contract "+k,s.structure_projection_count_contract[k],d.oldSchema.data.structure_projection_count_contract[k]);
 for(const k of ["hash_helper","jobs_wrapper"])eq("Retained inherited correction "+k,s.inherited_corrections[k],d.oldSchema.data.inherited_corrections[k]);
 eq("Native16 actual invocation count",d.adoption.data.actual_observer_invocations,2);
 eq("Native16 actual complete results",d.adoption.data.complete_results,1);
 eq("Native16 ratified invocation count",d.ratification.data.actual_observer_invocations,2);
 eq("Native16 ratified complete results",d.ratification.data.complete_observer_results,1);
 eq("Native16 original job log count",d.ratification.data.original_job_log_requests,1);
 eq("Native16 completion is not asserted for first invocation",d.ratification.data.first_observer_invocation_completion,"NOT_ASSERTED");
 eq("Exact recorded host-error status",d.errorHistory.data.status,"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE");
 eq("Exact prior history in manifest",p.baseline.native16_observer_error_history,d.errorHistory.pin);
 eq("Exact prior history in plan",p.prior_actual_authority.observer_error_history,d.errorHistory.pin);
 eq("Plan prior invocation history",{n:p.prior_actual_authority.actual_observer_invocations,complete:p.prior_actual_authority.complete_results,logs:p.prior_actual_authority.original_job_log_requests},{n:2,complete:1,logs:1});
 eq("Prior ratification pin",p.prior_actual_authority.ratification,d.ratification.pin);
 eq("Prior adoption ratified",d.ratification.data.adoption,d.adoption.pin);
 eq("Prior provider table ratified",d.ratification.data.providers,d.providers.pin);
 eq("Prior consumption ratified",d.ratification.data.current_consumption,d.current.pin);
 eq("Prior valid observation ratified",d.ratification.data.observation,d.priorObservation.pin);
 eq("Prior invalid serialization is separate",d.errorHistory.data.invalid_serialization.git_blob,"0967ef424bce6791893e9a57bb952f80fd536e93");
 return {schema:"P196_FINITE196_NATIVE17_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",comparisons:checks.length,findings,checks,syntax_only:true,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}