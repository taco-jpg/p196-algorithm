function checkNative24Observer(d,H){
 const checks=[],findings=[];const ck=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);};const eq=(l,a,b)=>ck(l,H.equal(a,b));
 for(const[k,w]of Object.entries(d.documents))eq("Whole bytes "+k,H.textPin(w.raw),w.pin);
 const p=d.plan.data,m=d.manifest.data,s=d.schema.data,old=d.oldPlan.data;
 function inv(n,w,a,b){eq(n+" original bytes",w.before_utf8,a);eq(n+" new bytes",w.after_utf8,b);eq(n+" old pin",w.before,H.textPin(a));eq(n+" new pin",w.after,H.textPin(b));let f=a;for(const e of w.ordered_edits){eq(n+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(n+" whole forward",f,b);let r=b;for(const e of [...w.ordered_edits].reverse()){eq(n+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(n+" whole inverse",r,a);}
 inv("Source",d.sourceInverse.data,d.oldSource.raw,d.source.raw);inv("Plan",d.planInverse.data,d.oldPlan.raw,d.plan.raw);inv("Schema",d.schemaInverse.data,d.oldSchema.raw,d.schema.raw);
 eq("Eleven source identity regions",d.sourceInverse.data.ordered_edits.length,11);
 eq("Entire gate body literal",d.source.raw.replaceAll("NATIVE24","NATIVE23").replaceAll("Native24","Native23").replaceAll("native24","native23").replace("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";","const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"),d.oldSource.raw);
 ck("Syntax only",(()=>{try{new Function(d.source.raw);return true;}catch{return false;}})());
 eq("Plan schema",p.schema,"P196_FINITE196_NATIVE24_OBSERVER_PLAN_V1");eq("Fixed four source order",p.targets,m.build_order);eq("Full baseline",p.baseline,m.baseline);eq("Counts",p.counts,m.counts);
 eq("Exact fixed counts",p.counts,{copied_providers:163,copied_object_bytes:84608296,new_sources:4,source_bytes:43484,drivers:4,driver_bytes:4480,public_types:9,ordered_audits:9});
 for(const k of ["controller","manifest","workflow"]){eq("Frozen "+k,p.frozen[k],d[k].pin);eq("Activation "+k,p.original_activation[k],d[k].pin);}
 eq("Resource bounds",p.limits,m.limits);eq("Runtime literal",p.expected_runtime,old.expected_runtime);eq("Runtime archive",p.expected_runtime.archive,m.runtime.archive);eq("Runtime executable",p.expected_runtime.executable,m.runtime.executable);eq("SDK modules",p.official_sdk_modules,m.official_sdk_modules);eq("Axioms literal",p.allowed_axioms,old.allowed_axioms);
 eq("Current count",p.excluded_source_count,1080);eq("Ledger count",d.current.data.count,1080);eq("Ledger length",d.current.data.excluded_source_ids.length,1080);eq("Ledger uniqueness",new Set(d.current.data.excluded_source_ids).size,1080);
 eq("Current pin",p.baseline.current1080,d.current.pin);eq("Provider pin",p.baseline.actual163,d.providers.pin);
 const rows=d.providers.data.providers.map(q=>({module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in q).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("163 provider projections",rows.length,163);eq("First162 projections literal",rows.slice(0,162),old.expected_restore.providers);
 for(let i=0;i<rows.length;i++)eq("Provider projection "+i,p.expected_restore.providers[i],rows[i]);
 eq("Restore exact",p.expected_restore,{authority:m.baseline,providers:rows,provider_count:163,object_bytes:84608296,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});eq("Object byte total",rows.reduce((n,q)=>n+q.object.bytes,0),84608296);
 eq("Inputs verified exact",p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1080,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i];eq("Index "+i,t.index,i);eq("Ordered audits "+i,t.audits,t.public_type_audit.audits);eq("Structure fields "+i,t.public_type_audit.structure_field_count,0);ck("Unconsumed source "+i,!d.current.data.excluded_source_ids.includes(t.source.git_blob));}
 eq("Source bytes",p.targets.reduce((n,t)=>n+t.source.bytes,0),43484);eq("Driver bytes",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),4480);eq("Type sum",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),9);eq("Audit sum",p.targets.reduce((n,t)=>n+t.audits.length,0),9);

 for(const k of ["historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Literal history "+k,p[k],old[k]);
 const a=p.prior_actual_authority,r=d.ratification.data;
 for(const[k,w]of Object.entries({adoption:d.adoption,observer:d.oldSource,observer_plan:d.oldPlan,observation:d.priorObservation,ratification:d.ratification}))eq("Prior "+k,a[k],w.pin);
 eq("Prior findings",d.priorObservation.data.findings,[]);eq("Prior comparisons",d.priorObservation.data.comparisons,412);
 eq("Native23 ratified providers",r.providers,d.providers.pin);eq("Native23 ratified current",r.current,d.current.pin);eq("Native23 ratified adoption",r.adoption,d.adoption.pin);eq("Native23 ratified observation",r.observation,d.priorObservation.pin);
 eq("Current prior execution",{observer:a.actual_observer_invocations,complete:a.complete_results,logs:a.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native23 adoption execution",{observer:d.adoption.data.actual_observer_invocations,complete:d.adoption.data.complete_results,logs:d.adoption.data.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native23 ratified execution",{observer:r.execution.actual_observer_invocations,complete:r.execution.complete_observer_results,adopter:r.execution.actual_adopter_invocations,logs:r.execution.original_log_requests},{observer:1,complete:1,adopter:1,logs:1});
 eq("Native16 preserved execution",a.prior_native16_observer_execution,d.adoption.data.prior_native16_observer_execution);eq("Native16 observer2",a.prior_native16_observer_execution.actual_observer_invocations,2);eq("Native16 complete1",a.prior_native16_observer_execution.complete_results,1);eq("Exact host history",a.prior_native16_observer_error_history,d.errorHistory.pin);eq("Baseline host history",p.baseline.native16_observer_error_history,d.errorHistory.pin);eq("Host status",d.errorHistory.data.status,"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE");


 eq("Native23 sole actual admission",a.source_and_type_admissions,1);eq("Native23 two consumed",a.consumed,2);
 for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])eq("Native23 exact prior scope "+k,a[k],d.adoption.data[k]);
 eq("Native23 rejected old TwoCell",a.rejected_sources.length,1);eq("Native23 uninvoked Primitive",a.uninvoked.length,1);
 eq("Native23 rejected source",a.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305");
 eq("Native23 uninvoked source",a.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac");
 eq("Native23 ratified rejected",r.rejected_sources,a.rejected_sources);eq("Native23 ratified uninvoked",r.uninvoked_sources,a.uninvoked);
 eq("Native23 publication calls",a.native23_publication_history.publisher_invocations,2);eq("Native23 sole actual activation",a.native23_publication_history.actual_native_activations,1);
 eq("Native23 activation receipt",a.native23_publication_history.activation_receipt,d.prior_activation_receipt.pin);eq("Native23 lost-CAS zero-entry record",a.native23_publication_history.lost_CAS_no_entry,d.prior_publication_recovery.pin);
 eq("Native23 ratified publication calls",r.execution.publisher_invocations,2);eq("Native23 ratified actual activation",r.execution.actual_native_activations,1);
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
 eq("Authority checkpoint",p.baseline.native23_adoption_checkpoint,d.authorityCheckpoint.data.commit);eq("Authority readback",p.baseline.native23_adoption_checkpoint_readback,d.authorityCheckpoint.pin);eq("Authority readback status",d.authorityCheckpoint.data.status,"ALL_PATHS_MATCH");eq("Authority mismatches",d.authorityCheckpoint.data.mismatches,0);
 eq("Schema source",s.source,d.source.pin);eq("Schema plan",s.plan,d.plan.pin);eq("Schema counts",s.counts,p.counts);eq("Entry point",s.entry_point,"await observeFinite196Native24(planRaw,input,readMember)");
 for(const[k,q]of [["run_id","id"],["job_id","job_id"],["head","head"]])eq("Schema origin "+k,s.root_custody[k],p.expected_run[q]);
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Inherited schema "+k,s[k],d.oldSchema.data[k]);
 eq("Dynamic structure counts",s.structure_projection_count_contract.current_order,p.targets.map(t=>t.public_type_audit.structure_field_count));eq("Structure source",s.structure_projection_count_contract.source,"exact frozen Native24 manifest");
 for(const k of ["field","expected","other_receipt_fields"])eq("Literal structure contract "+k,s.structure_projection_count_contract[k],d.oldSchema.data.structure_projection_count_contract[k]);
 for(const k of ["hash_helper","jobs_wrapper"])eq("Inherited correction "+k,s.inherited_corrections[k],d.oldSchema.data.inherited_corrections[k]);
 eq("Author execution",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});eq("Schema execution",s.execution,{actual_observer_invocations_by_author:0,native_invocations:0,endpoint_requests:0,activation_invocations:0,ref_actions:0});
 eq("No invented outcomes",Object.keys(p).filter(k=>/admitted_candidates|source_dispositions|current_partition/.test(k)),[]);
 if(d.binding_phase==="UNBOUND"){
  eq("Unbound status",p.status,"PREPARATION_ONLY_ROOT_ACTIVATION_AND_ORIGINAL_RUNTIME_IDENTITIES_UNBOUND");const paths=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.job_id","expected_run.head","expected_run.stage","root_stage_readback"];eq("Eleven explicit placeholders",p.unbound_fields,paths);for(const path of paths)eq("Unbound "+path,path.split(".").reduce((v,k)=>v[k],p),null);
 }else{
  eq("Final status",p.status,"FROZEN_CURRENT_NATIVE24_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");eq("No placeholders",p.unbound_fields,[]);eq("Exact original run",p.expected_run,d.origin.expected_run);eq("Exact original activation",p.original_activation,d.activation.data);
  for(const k of ["controller","manifest","workflow"]){eq("Root peer "+k,d.peer.data.subject[k],d[k].pin);eq("Flat release "+k,d.release.data[k],d[k].pin);}
  eq("Control peer status",d.peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE24_CONTROL");eq("Control peer findings",d.peer.data.findings,[]);eq("Frozen control peer",p.frozen.control_peer,d.peer.pin);eq("Frozen release",p.frozen.release,d.release.pin);eq("Frozen activation",p.frozen.activation,d.activation.pin);
  eq("Original parent",p.expected_run.stage,d.activation.data.stage_commit);eq("Original peer",d.activation.data.peer,d.peer.pin);eq("Original release",d.activation.data.release,d.release.pin);eq("Publication checkpoint",d.stage.data.commit,d.origin.publication_checkpoint);eq("Stage readback",p.root_stage_readback,d.stage.pin);eq("Stage status",d.stage.data.status,"ALL_PATHS_MATCH");eq("Stage mismatches",d.stage.data.mismatches,0);
 }
 return {schema:"P196_FINITE196_NATIVE24_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",binding_phase:d.binding_phase,comparisons:checks.length,findings,checks,syntax_only:true,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}
function rootReviewNative24Observer(d,A,priorPeer,H){
 const r=checkNative24Observer(d,H),base=r.comparisons,ck=(label,v)=>r.checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b)),p=d.plan.data,o=d.origin;
 eq("prior peer closed",priorPeer.status,"CLOSED_COMPACT_FINITE196_NATIVE23_OBSERVER");
 eq("prior peer whole subject",priorPeer.subject,{source:d.oldSource.pin,plan:d.oldPlan.pin,schema:d.oldSchema.pin});
 eq("prior peer findings",priorPeer.findings,[]);
 eq("current complete API subject",A.subject,{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin});
 eq("API counts",A.counts,p.counts); eq("API frozen",A.frozen,p.frozen);eq("API original run",A.original_run,p.expected_run);
 eq("initial publication checkpoint",A.publication.checkpoint,o.publication_checkpoint);
 eq("actual successful activation parent",A.publication.actual_activation_parent,p.expected_run.stage);
 eq("initial publication readback",A.publication.stage_readback,d.stage.pin);
 eq("publication recovery",A.publication.publication_recovery,o.publication_recovery);
 eq("activation receipt",A.publication.activation_receipt,o.activation_receipt);
 eq("publisher attempts and actual activation",[A.publication.publisher_invocations,A.publication.actual_native_activations,A.publication.first_candidate_workflow_runs],[1,1,0]);
 eq("exact run binding",p.expected_run,o.expected_run);
 const edits=d.sourceInverse.data.ordered_edits;eq("exact eleven source substitutions",edits.length,11);
 for(const [i,e]of edits.entries())ck("permitted source substitution "+i,[["NATIVE23","NATIVE24"],["Native23","Native24"],["native23","native24"]].some(([a,b])=>e.before===a&&e.after===b)||(e.before==="const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"&&e.after==="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 ck("no endpoint or native API in observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 ck("exact callable awaited entry",typeof new Function(d.source.raw+";return observeFinite196Native24;")()==="function");
 eq("current163 complete provider rows",d.providers.data.providers.length,163);
 eq("copy count and bytes",[p.expected_restore.provider_count,p.expected_restore.object_bytes],[163,84608296]);
 eq("current1080 consumed ledger",p.excluded_source_count,1080);
 eq("fixed source selection",p.targets.map(x=>[x.module,x.source.git_blob]),[["P196.OriginalMotifTwoCellGrowth","2a6e81d68cf0830792e3fa01eceb6ca6070f31b2"],["P196.OriginalMotifPrimitiveTwoObstruction","7306761cdae65e079bc0203e9b3bd061a3b507ac"],["P196.OriginalMotifEighteenObstruction","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b"],["P196.OriginalMotifNineRightDefect","f84c7f76c4ba5540df6233a7065c850de3df869e"]]);
 eq("complete public type counts",p.targets.map(x=>x.public_type_audit.public_type_count),[2,2,3,2]);
 eq("no structure projection targets",p.targets.map(x=>x.public_type_audit.structure_field_count),[0,0,0,0]);
 eq("historical Native23 exact partition",[A.inherited.native23_source_and_type_admissions,A.inherited.native23_consumed_sources,A.inherited.native23_rejected_sources,A.inherited.native23_uninvoked_sources],[1,2,d.adoption.data.rejected_sources,d.adoption.data.uninvoked]);
 eq("historical Native23 observer accounting",[A.inherited.native23_observer_invocations,A.inherited.native23_complete_results],[1,1]);
 eq("older Native16 distinct history",[A.inherited.native16_observer_invocations,A.inherited.native16_complete_results,A.inherited.native16_host_error],[2,1,d.errorHistory.pin]);
 eq("original activation body",p.original_activation,d.activation.data);
 eq("static author entered nothing",A.execution,{actual_observer_invocations_by_author:0,native_invocations:0,endpoint_requests:0,activation_invocations:0,ref_actions:0});
 eq("current provider pin",A.baseline.providers,d.providers.pin);eq("current exclusion pin",A.baseline.current,d.current.pin);
 eq("prior adoption pin",A.baseline.adoption,d.adoption.pin);eq("prior ratification pin",A.baseline.ratification,d.ratification.pin);
 r.schema="P196_NATIVE24_ROOT_OBSERVER_STATIC_CHECKS_V1";r.comparisons=r.checks.length;r.independent_root_checks=r.comparisons-base;r.findings=r.checks.filter(x=>!x.matched);r.status=r.findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW";return r;
}
