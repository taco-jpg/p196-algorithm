function checkNative25Observer(d,H){
 const checks=[],findings=[];const ck=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);};const eq=(l,a,b)=>ck(l,H.equal(a,b));
 for(const[k,w]of Object.entries(d.documents))eq("Whole bytes "+k,H.textPin(w.raw),w.pin);
 const p=d.plan.data,m=d.manifest.data,s=d.schema.data,old=d.oldPlan.data;
 function inv(n,w,a,b){eq(n+" original bytes",w.before_utf8,a);eq(n+" new bytes",w.after_utf8,b);eq(n+" old pin",w.before,H.textPin(a));eq(n+" new pin",w.after,H.textPin(b));let f=a;for(const e of w.ordered_edits){eq(n+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(n+" whole forward",f,b);let r=b;for(const e of [...w.ordered_edits].reverse()){eq(n+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(n+" whole inverse",r,a);}
 inv("Source",d.sourceInverse.data,d.oldSource.raw,d.source.raw);inv("Plan",d.planInverse.data,d.oldPlan.raw,d.plan.raw);inv("Schema",d.schemaInverse.data,d.oldSchema.raw,d.schema.raw);
 eq("Eleven source identity regions",d.sourceInverse.data.ordered_edits.length,11);
 eq("Entire gate body literal",d.source.raw.replaceAll("NATIVE25","NATIVE24").replaceAll("Native25","Native24").replaceAll("native25","native24").replace("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";","const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"),d.oldSource.raw);
 ck("Syntax only",(()=>{try{new Function(d.source.raw);return true;}catch{return false;}})());
 eq("Plan schema",p.schema,"P196_FINITE196_NATIVE25_OBSERVER_PLAN_V1");eq("Fixed five source order",p.targets,m.build_order);eq("Full baseline",p.baseline,m.baseline);eq("Counts",p.counts,m.counts);
 eq("Exact fixed counts",p.counts,{copied_providers:164,copied_object_bytes:84910496,new_sources:5,source_bytes:70465,drivers:5,driver_bytes:6728,public_types:12,ordered_audits:12});
 for(const k of ["controller","manifest","workflow"]){eq("Frozen "+k,p.frozen[k],d[k].pin);eq("Activation "+k,p.original_activation[k],d[k].pin);}
 eq("Resource bounds",p.limits,m.limits);eq("Runtime literal",p.expected_runtime,old.expected_runtime);eq("Runtime archive",p.expected_runtime.archive,m.runtime.archive);eq("Runtime executable",p.expected_runtime.executable,m.runtime.executable);eq("SDK modules",p.official_sdk_modules,m.official_sdk_modules);eq("Axioms literal",p.allowed_axioms,old.allowed_axioms);
 eq("Current count",p.excluded_source_count,1084);eq("Ledger count",d.current.data.count,1084);eq("Ledger length",d.current.data.excluded_source_ids.length,1084);eq("Ledger uniqueness",new Set(d.current.data.excluded_source_ids).size,1084);
 eq("Current pin",p.baseline.current1084,d.current.pin);eq("Provider pin",p.baseline.actual164,d.providers.pin);
 const rows=d.providers.data.providers.map(q=>({module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in q).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("164 provider projections",rows.length,164);eq("First163 projections literal",rows.slice(0,163),old.expected_restore.providers);
 for(let i=0;i<rows.length;i++)eq("Provider projection "+i,p.expected_restore.providers[i],rows[i]);
 eq("Restore exact",p.expected_restore,{authority:m.baseline,providers:rows,provider_count:164,object_bytes:84910496,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});eq("Object byte total",rows.reduce((n,q)=>n+q.object.bytes,0),84910496);
 eq("Inputs verified exact",p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1084,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i];eq("Index "+i,t.index,i);eq("Ordered audits "+i,t.audits,t.public_type_audit.audits);eq("Structure fields "+i,t.public_type_audit.structure_field_count,0);ck("Unconsumed source "+i,!d.current.data.excluded_source_ids.includes(t.source.git_blob));}
 eq("Source bytes",p.targets.reduce((n,t)=>n+t.source.bytes,0),70465);eq("Driver bytes",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),6728);eq("Type sum",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),12);eq("Audit sum",p.targets.reduce((n,t)=>n+t.audits.length,0),12);

 for(const k of ["historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Literal history "+k,p[k],old[k]);
 const a=p.prior_actual_authority,r=d.ratification.data;
 for(const[k,w]of Object.entries({adoption:d.adoption,observer:d.oldSource,observer_plan:d.oldPlan,observation:d.priorObservation,ratification:d.ratification}))eq("Prior "+k,a[k],w.pin);
 eq("Prior findings",d.priorObservation.data.findings,[]);eq("Prior comparisons",d.priorObservation.data.comparisons,565);
 eq("Native24 ratified providers",r.providers,d.providers.pin);eq("Native24 ratified current",r.current,d.current.pin);eq("Native24 ratified adoption",r.adoption,d.adoption.pin);eq("Native24 ratified observation",r.observation,d.priorObservation.pin);
 eq("Current prior execution",{observer:a.actual_observer_invocations,complete:a.complete_results,logs:a.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native24 adoption execution",{observer:d.adoption.data.actual_observer_invocations,complete:d.adoption.data.complete_results,logs:d.adoption.data.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native24 ratified execution",r.execution,{original_log_requests:1,actual_observer_invocations:1,complete_observer_results:1,actual_adopter_invocations:2,complete_adopter_results:2,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:1,prior_provider_or_type_replays:0,old_original_endpoint_requests:0});
 eq("Native16 preserved execution",a.prior_native16_observer_execution,d.adoption.data.prior_native16_observer_execution);eq("Native16 observer2",a.prior_native16_observer_execution.actual_observer_invocations,2);eq("Native16 complete1",a.prior_native16_observer_execution.complete_results,1);eq("Exact host history",a.prior_native16_observer_error_history,d.errorHistory.pin);eq("Baseline host history",p.baseline.native16_observer_error_history,d.errorHistory.pin);eq("Host status",d.errorHistory.data.status,"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE");
 eq("Native24 sole actual admission",a.source_and_type_admissions,1);eq("Native24 four consumed",a.consumed,4);
 for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])eq("Native24 exact prior scope "+k,a[k],d.adoption.data[k]);
 eq("Native24 rejected source identities",a.rejected_sources.map(x=>x.source.git_blob),["7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"]);
 eq("Native24 explicit zero uninvoked",a.uninvoked,[]);eq("Native24 admitted TwoCell",d.adoption.data.source_and_type_admissions.map(x=>x.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2"]);
 eq("Native24 ratified rejected",r.rejected_sources,a.rejected_sources);eq("Native24 ratified uninvoked",r.uninvoked_sources,a.uninvoked);
 eq("Native24 sole publication",a.native24_publication_history,{publisher_invocations:1,actual_native_activations:1,activation_receipt:d.prior_activation_receipt.pin});
 eq("Native24 exact data recovery projection",a.native24_data_adopter_history,{actual_adopter_invocations:2,complete_adopter_results:2,distinct_adopter_results:1,receipt:d.adopter_receipt.pin,resolved_history:d.resolved_history.pin,initial_uncertainty:d.initial_uncertainty.pin,execution:r.execution});
 eq("Native24 ratification receipt",r.adopter_actual_receipt,d.adopter_receipt.pin);eq("Native24 ratification resolved history",r.adopter_host_reset_history,d.resolved_history.pin);
 eq("Native24 exact completed recovery counts",[d.resolved_history.data.total_data_builder_evaluations,d.resolved_history.data.completed_data_builder_evaluations,d.resolved_history.data.distinct_immutable_results],[2,2,1]);
 eq("Prior result existed before recovery write",d.resolved_history.data.prior_result_whole_blob_present_before_recovery_write,true);eq("Original reset uncertainty retained",d.resolved_history.data.initial_history,d.initial_uncertainty.pin);
 eq("Native24 recovery input and result",[d.resolved_history.data.input,d.resolved_history.data.result],[d.adopter_receipt.data.input,d.adopter_receipt.data.result]);
 eq("Native23 earlier publication history literal",a.native23_publication_history,old.prior_actual_authority.native23_publication_history);
 eq("Native23 earlier observer history exact",a.prior_native23_observer_execution,d.adoption.data.prior_native23_observer_execution);eq("Native23 earlier ratification exact",a.prior_native23_ratification,d.adoption.data.prior_native23_ratification);
 eq("Native22 separate execution preserved",a.prior_native22_observer_execution,d.adoption.data.prior_native22_observer_execution);
 eq("Native22 observer1",a.prior_native22_observer_execution.actual_observer_invocations,1);eq("Native22 complete1",a.prior_native22_observer_execution.complete_results,1);
 eq("Native22 exact ratification",a.prior_native22_ratification,d.adoption.data.prior_native22_ratification);
 eq("Native21 separate execution preserved",a.prior_native21_observer_execution,d.adoption.data.prior_native21_observer_execution);
 eq("Native21 observer1",a.prior_native21_observer_execution.actual_observer_invocations,1);eq("Native21 complete1",a.prior_native21_observer_execution.complete_results,1);
 eq("Native21 exact ratification",a.prior_native21_ratification,d.adoption.data.prior_native21_ratification);
 eq("Native20 separate execution preserved",a.prior_native20_observer_execution,d.adoption.data.prior_native20_observer_execution);
 eq("Native20 observer1",a.prior_native20_observer_execution.actual_observer_invocations,1);eq("Native20 complete1",a.prior_native20_observer_execution.complete_results,1);
 eq("Native20 exact ratification",a.prior_native20_ratification,d.adoption.data.prior_native20_ratification);
 eq("Native19 separate execution preserved",a.prior_native19_observer_execution,d.adoption.data.prior_native19_observer_execution);
 eq("Native19 observer1",a.prior_native19_observer_execution.actual_observer_invocations,1);eq("Native19 complete1",a.prior_native19_observer_execution.complete_results,1);
 eq("Native19 exact ratification",a.prior_native19_ratification,d.adoption.data.prior_native19_ratification);
 eq("Native18 separate execution preserved",a.prior_native18_observer_execution,d.adoption.data.prior_native18_observer_execution);
 eq("Native18 observer1",a.prior_native18_observer_execution.actual_observer_invocations,1);eq("Native18 complete1",a.prior_native18_observer_execution.complete_results,1);
 eq("Native18 exact ratification",a.prior_native18_ratification,d.adoption.data.prior_native18_ratification);
 eq("Native17 separate execution preserved",a.prior_native17_observer_execution,d.adoption.data.prior_native17_observer_execution);
 eq("Native17 observer1",a.prior_native17_observer_execution.actual_observer_invocations,1);
 eq("Native17 complete1",a.prior_native17_observer_execution.complete_results,1);
 eq("Native17 exact ratification",a.prior_native17_ratification,d.adoption.data.prior_native17_ratification);
 eq("Authority checkpoint",p.baseline.native24_adoption_checkpoint,d.authorityCheckpoint.data.commit);eq("Authority readback",p.baseline.native24_adoption_checkpoint_readback,d.authorityCheckpoint.pin);eq("Authority readback status",d.authorityCheckpoint.data.status,"ALL_PATHS_MATCH");eq("Authority mismatches",d.authorityCheckpoint.data.mismatches,0);
 eq("Schema source",s.source,d.source.pin);eq("Schema plan",s.plan,d.plan.pin);eq("Schema counts",s.counts,p.counts);eq("Entry point",s.entry_point,"await observeFinite196Native25(planRaw,input,readMember)");
 for(const[k,q]of [["run_id","id"],["job_id","job_id"],["head","head"]])eq("Schema origin "+k,s.root_custody[k],p.expected_run[q]);
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Inherited schema "+k,s[k],d.oldSchema.data[k]);
 eq("Dynamic structure counts",s.structure_projection_count_contract.current_order,p.targets.map(t=>t.public_type_audit.structure_field_count));eq("Structure source",s.structure_projection_count_contract.source,"exact frozen Native25 manifest");
 for(const k of ["field","expected","other_receipt_fields"])eq("Literal structure contract "+k,s.structure_projection_count_contract[k],d.oldSchema.data.structure_projection_count_contract[k]);
 for(const k of ["hash_helper","jobs_wrapper"])eq("Inherited correction "+k,s.inherited_corrections[k],d.oldSchema.data.inherited_corrections[k]);
 eq("Author execution",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});eq("Schema execution",s.execution,{actual_observer_invocations_by_author:0,native_invocations:0,endpoint_requests:0,activation_invocations:0,ref_actions:0});
 eq("No invented outcomes",Object.keys(p).filter(k=>/admitted_candidates|source_dispositions|current_partition/.test(k)),[]);
 if(d.binding_phase==="UNBOUND"){
  eq("Unbound status",p.status,"PREPARATION_ONLY_ROOT_ACTIVATION_AND_ORIGINAL_RUNTIME_IDENTITIES_UNBOUND");const paths=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.job_id","expected_run.head","expected_run.stage","root_stage_readback"];eq("Eleven explicit placeholders",p.unbound_fields,paths);for(const path of paths)eq("Unbound "+path,path.split(".").reduce((v,k)=>v[k],p),null);
 }else{
  eq("Final status",p.status,"FROZEN_CURRENT_NATIVE25_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");eq("No placeholders",p.unbound_fields,[]);eq("Exact original run",p.expected_run,d.origin.expected_run);eq("Exact original activation",p.original_activation,d.activation.data);
  for(const k of ["controller","manifest","workflow"]){eq("Root peer "+k,d.peer.data.subject[k],d[k].pin);eq("Flat release "+k,d.release.data[k],d[k].pin);}
  eq("Control peer status",d.peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE25_CONTROL");eq("Control peer findings",d.peer.data.findings,[]);eq("Frozen control peer",p.frozen.control_peer,d.peer.pin);eq("Frozen release",p.frozen.release,d.release.pin);eq("Frozen activation",p.frozen.activation,d.activation.pin);
  eq("Original parent",p.expected_run.stage,d.activation.data.stage_commit);eq("Original peer",d.activation.data.peer,d.peer.pin);eq("Original release",d.activation.data.release,d.release.pin);eq("Publication checkpoint",d.stage.data.commit,d.origin.publication_checkpoint);eq("Stage readback",p.root_stage_readback,d.stage.pin);eq("Stage status",d.stage.data.status,"ALL_PATHS_MATCH");eq("Stage mismatches",d.stage.data.mismatches,0);
 }
 return {schema:"P196_FINITE196_NATIVE25_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",binding_phase:d.binding_phase,comparisons:checks.length,findings,checks,syntax_only:true,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}
function rootReviewNative25Observer(d,A,priorPeer,H){
 const r=checkNative25Observer(d,H),base=r.comparisons,ck=(label,v)=>r.checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b)),p=d.plan.data,o=d.origin;
 eq("prior peer closed",priorPeer.status,"CLOSED_COMPACT_FINITE196_NATIVE24_OBSERVER");
 eq("prior peer whole subject",priorPeer.subject,{source:d.oldSource.pin,plan:d.oldPlan.pin,schema:d.oldSchema.pin});
 eq("prior peer findings",priorPeer.findings,[]);
 eq("current complete API subject",A.subject,{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin});
 eq("API counts",A.counts,p.counts); eq("API frozen",A.frozen,p.frozen);eq("API original run",A.original_run,p.expected_run);
 eq("authority checkpoint",A.publication.authority_checkpoint,"5e3d3215d4c81e10dcac580332d196e6493351be");
 eq("actual successful activation parent",A.publication.actual_activation_parent,p.expected_run.stage);
 eq("initial publication readback",A.publication.stage_readback,d.stage.pin);
 eq("authority readback",A.publication.authority_readback,d.authorityCheckpoint.pin);
 eq("activation receipt",A.publication.activation_receipt,d.actualActivationReceipt.pin);
 eq("publisher attempts and actual activation",[A.publication.publisher_invocations,A.publication.actual_native_activations],[1,1]);
 eq("exact run binding",p.expected_run,o.expected_run);
 const edits=d.sourceInverse.data.ordered_edits;eq("exact eleven source substitutions",edits.length,11);
 for(const [i,e]of edits.entries())ck("permitted source substitution "+i,[["NATIVE24","NATIVE25"],["Native24","Native25"],["native24","native25"]].some(([a,b])=>e.before===a&&e.after===b)||(e.before==="const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"&&e.after==="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 ck("no endpoint or native API in observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 ck("exact callable awaited entry",typeof new Function(d.source.raw+";return observeFinite196Native25;")()==="function");
 eq("current164 complete provider rows",d.providers.data.providers.length,164);
 eq("copy count and bytes",[p.expected_restore.provider_count,p.expected_restore.object_bytes],[164,84910496]);
 eq("current1084 consumed ledger",p.excluded_source_count,1084);
 eq("fixed source selection",p.targets.map(x=>[x.module,x.source.git_blob]),d.manifest.data.build_order.map(x=>[x.module,x.source.git_blob]));
 eq("complete public type counts",p.targets.map(x=>x.public_type_audit.public_type_count),[2,3,2,2,3]);
 eq("no structure projection targets",p.targets.map(x=>x.public_type_audit.structure_field_count),[0,0,0,0,0]);
 eq("actual Native24 reset accounting",[A.inherited.native24_data_recovery.actual_adopter_invocations,A.inherited.native24_data_recovery.complete_adopter_results,A.inherited.native24_data_recovery.distinct_adopter_results],[2,2,1]);
 eq("whole prior execution",A.inherited.native24_data_recovery.execution,d.ratification.data.execution);
 eq("literal reset pins",[A.inherited.native24_data_recovery.receipt,A.inherited.native24_data_recovery.resolved_history,A.inherited.native24_data_recovery.initial_uncertainty],[d.adopter_receipt.pin,d.resolved_history.pin,d.initial_uncertainty.pin]);
 eq("Native16 retained history",A.inherited.native16_host_error,d.errorHistory.pin);
 eq("original activation body",p.original_activation,d.activation.data);
 eq("static author entered nothing",A.execution,{actual_observer_invocations:0,actual_adopter_invocations:0,native_invocations:0,original_endpoint_requests:0,activation_invocations:0,ref_actions:0});
 eq("current provider pin",A.baseline.providers,d.providers.pin);eq("current exclusion pin",A.baseline.current,d.current.pin);
 eq("prior adoption pin",A.baseline.adoption,d.adoption.pin);eq("prior ratification pin",A.baseline.ratification,d.ratification.pin);
 r.schema="P196_NATIVE25_ROOT_OBSERVER_STATIC_CHECKS_V1";r.comparisons=r.checks.length;r.independent_root_checks=r.comparisons-base;r.findings=r.checks.filter(x=>!x.matched);r.status=r.findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW";return r;
}
