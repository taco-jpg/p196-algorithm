function checkNative22Observer(d,H){
 const checks=[],findings=[];const ck=(label,ok)=>{checks.push({label,matched:!!ok});if(!ok)findings.push(label);};const eq=(l,a,b)=>ck(l,H.equal(a,b));
 for(const[k,w]of Object.entries(d.documents))eq("Whole bytes "+k,H.textPin(w.raw),w.pin);
 const p=d.plan.data,m=d.manifest.data,s=d.schema.data,old=d.oldPlan.data;
 function inv(n,w,a,b){eq(n+" original bytes",w.before_utf8,a);eq(n+" new bytes",w.after_utf8,b);eq(n+" old pin",w.before,H.textPin(a));eq(n+" new pin",w.after,H.textPin(b));let f=a;for(const e of w.ordered_edits){eq(n+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(n+" whole forward",f,b);let r=b;for(const e of [...w.ordered_edits].reverse()){eq(n+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(n+" whole inverse",r,a);}
 inv("Source",d.sourceInverse.data,d.oldSource.raw,d.source.raw);inv("Plan",d.planInverse.data,d.oldPlan.raw,d.plan.raw);inv("Schema",d.schemaInverse.data,d.oldSchema.raw,d.schema.raw);
 eq("Eleven source identity regions",d.sourceInverse.data.ordered_edits.length,11);
 eq("Entire gate body literal",d.source.raw.replaceAll("NATIVE22","NATIVE21").replaceAll("Native22","Native21").replaceAll("native22","native21").replace("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";","const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"),d.oldSource.raw);
 ck("Syntax only",(()=>{try{new Function(d.source.raw);return true;}catch{return false;}})());
 eq("Plan schema",p.schema,"P196_FINITE196_NATIVE22_OBSERVER_PLAN_V1");eq("Fixed three source order",p.targets,m.build_order);eq("Full baseline",p.baseline,m.baseline);eq("Counts",p.counts,m.counts);
 eq("Exact fixed counts",p.counts,{copied_providers:159,copied_object_bytes:83752408,new_sources:3,source_bytes:18907,drivers:3,driver_bytes:2911,public_types:5,ordered_audits:5});
 for(const k of ["controller","manifest","workflow"]){eq("Frozen "+k,p.frozen[k],d[k].pin);eq("Activation "+k,p.original_activation[k],d[k].pin);}
 eq("Resource bounds",p.limits,m.limits);eq("Runtime literal",p.expected_runtime,old.expected_runtime);eq("Runtime archive",p.expected_runtime.archive,m.runtime.archive);eq("Runtime executable",p.expected_runtime.executable,m.runtime.executable);eq("SDK modules",p.official_sdk_modules,m.official_sdk_modules);eq("Axioms literal",p.allowed_axioms,old.allowed_axioms);
 eq("Current count",p.excluded_source_count,1075);eq("Ledger count",d.current.data.count,1075);eq("Ledger length",d.current.data.excluded_source_ids.length,1075);eq("Ledger uniqueness",new Set(d.current.data.excluded_source_ids).size,1075);
 eq("Current pin",p.baseline.current1075,d.current.pin);eq("Provider pin",p.baseline.actual159,d.providers.pin);
 const rows=d.providers.data.providers.map(q=>({module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in q).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("159 provider projections",rows.length,159);eq("First156 projections literal",rows.slice(0,156),old.expected_restore.providers);
 for(let i=0;i<rows.length;i++)eq("Provider projection "+i,p.expected_restore.providers[i],rows[i]);
 eq("Restore exact",p.expected_restore,{authority:m.baseline,providers:rows,provider_count:159,object_bytes:83752408,provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,old_archive_downloads:0});eq("Object byte total",rows.reduce((n,q)=>n+q.object.bytes,0),83752408);
 eq("Inputs verified exact",p.expected_inputs_verified,{manifest:d.manifest.pin,baseline:m.baseline,verified:p.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:m.counts,excluded_source_count:1075,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0});
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i];eq("Index "+i,t.index,i);eq("Ordered audits "+i,t.audits,t.public_type_audit.audits);eq("Structure fields "+i,t.public_type_audit.structure_field_count,0);ck("Unconsumed source "+i,!d.current.data.excluded_source_ids.includes(t.source.git_blob));}
 eq("Source bytes",p.targets.reduce((n,t)=>n+t.source.bytes,0),18907);eq("Driver bytes",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),2911);eq("Type sum",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),5);eq("Audit sum",p.targets.reduce((n,t)=>n+t.audits.length,0),5);

 for(const k of ["historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Literal history "+k,p[k],old[k]);
 const a=p.prior_actual_authority,r=d.ratification.data;
 for(const[k,w]of Object.entries({adoption:d.adoption,observer:d.oldSource,observer_plan:d.oldPlan,observation:d.priorObservation,ratification:d.ratification}))eq("Prior "+k,a[k],w.pin);
 eq("Prior findings",d.priorObservation.data.findings,[]);eq("Prior comparisons",d.priorObservation.data.comparisons,756);
 eq("Native21 ratified providers",r.providers,d.providers.pin);eq("Native21 ratified current",r.current,d.current.pin);eq("Native21 ratified adoption",r.adoption,d.adoption.pin);eq("Native21 ratified observation",r.observation,d.priorObservation.pin);
 eq("Current prior execution",{observer:a.actual_observer_invocations,complete:a.complete_results,logs:a.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native21 adoption execution",{observer:d.adoption.data.actual_observer_invocations,complete:d.adoption.data.complete_results,logs:d.adoption.data.original_job_log_requests},{observer:1,complete:1,logs:1});
 eq("Native21 ratified execution",{observer:r.execution.current_observer_invocations,complete:r.execution.current_complete_observer_results,adopter:r.execution.current_adopter_invocations,logs:r.execution.current_original_job_log_requests},{observer:1,complete:1,adopter:1,logs:1});
 eq("Native16 preserved execution",a.prior_native16_observer_execution,d.adoption.data.prior_native16_observer_execution);eq("Native16 observer2",a.prior_native16_observer_execution.actual_observer_invocations,2);eq("Native16 complete1",a.prior_native16_observer_execution.complete_results,1);eq("Exact host history",a.prior_native16_observer_error_history,d.errorHistory.pin);eq("Baseline host history",p.baseline.native16_observer_error_history,d.errorHistory.pin);eq("Host status",d.errorHistory.data.status,"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE");


 eq("Native21 three actual admissions",a.source_and_type_admissions,3);eq("Native21 four consumed",a.consumed,4);
 eq("Native21 exact actual rejection",a.rejected_sources,d.adoption.data.rejected_sources);
 eq("Native21 one rejected source",a.rejected_sources.length,1);
 eq("Native21 rejected old Trace identity",a.rejected_sources[0].source.git_blob,"632b057b73ea69c1a96ca35df6de3664f65d1dd3");
 eq("Native21 rejected old Trace consumption",a.rejected_sources[0].consumed,true);eq("Native21 rejected source unqualified",a.rejected_sources[0].admitted,false);
 eq("Native21 exact uninvoked scope",a.uninvoked,d.adoption.data.uninvoked);eq("Native21 one uninvoked",a.uninvoked.length,1);
 eq("Native21 uninvoked unchanged consumer",a.uninvoked[0].source.git_blob,"1846e2aa5790f1e9002725ce1625bd09feff71b2");
 eq("Native21 uninvoked consumer unconsumed",a.uninvoked[0].consumed,false);
 for(const k of ["unresolved_sources","no_source_entry"]){eq("Native21 explicit empty scope "+k,a[k],[]);eq("Actual prior empty scope "+k,d.adoption.data[k],[]);}
 eq("Native21 ratified exact uninvoked",r.uninvoked_sources,a.uninvoked);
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
 eq("Authority checkpoint",p.baseline.native21_adoption_checkpoint,d.authorityCheckpoint.data.commit);eq("Authority readback",p.baseline.native21_adoption_checkpoint_readback,d.authorityCheckpoint.pin);eq("Authority readback status",d.authorityCheckpoint.data.status,"ALL_PATHS_MATCH");eq("Authority mismatches",d.authorityCheckpoint.data.mismatches,0);
 eq("Schema source",s.source,d.source.pin);eq("Schema plan",s.plan,d.plan.pin);eq("Schema counts",s.counts,p.counts);eq("Entry point",s.entry_point,"await observeFinite196Native22(planRaw,input,readMember)");
 for(const[k,q]of [["run_id","id"],["job_id","job_id"],["head","head"]])eq("Schema origin "+k,s.root_custody[k],p.expected_run[q]);
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Inherited schema "+k,s[k],d.oldSchema.data[k]);
 eq("Dynamic structure counts",s.structure_projection_count_contract.current_order,p.targets.map(t=>t.public_type_audit.structure_field_count));eq("Structure source",s.structure_projection_count_contract.source,"exact frozen Native22 manifest");
 for(const k of ["field","expected","other_receipt_fields"])eq("Literal structure contract "+k,s.structure_projection_count_contract[k],d.oldSchema.data.structure_projection_count_contract[k]);
 for(const k of ["hash_helper","jobs_wrapper"])eq("Inherited correction "+k,s.inherited_corrections[k],d.oldSchema.data.inherited_corrections[k]);
 eq("Author execution",p.execution,{actual_observer_invocations:0,native_invocations:0,provider_invocations:0,old_original_endpoint_requests:0});eq("Schema execution",s.execution,{actual_observer_invocations_by_author:0,native_invocations:0,endpoint_requests:0,activation_invocations:0,ref_actions:0});
 eq("No invented outcomes",Object.keys(p).filter(k=>/admitted_candidates|source_dispositions|current_partition/.test(k)),[]);
 if(d.binding_phase==="UNBOUND"){
  eq("Unbound status",p.status,"PREPARATION_ONLY_ROOT_ACTIVATION_AND_ORIGINAL_RUNTIME_IDENTITIES_UNBOUND");const paths=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.job_id","expected_run.head","expected_run.stage","root_stage_readback"];eq("Eleven explicit placeholders",p.unbound_fields,paths);for(const path of paths)eq("Unbound "+path,path.split(".").reduce((v,k)=>v[k],p),null);
 }else{
  eq("Final status",p.status,"FROZEN_CURRENT_NATIVE22_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");eq("No placeholders",p.unbound_fields,[]);eq("Exact original run",p.expected_run,d.origin.expected_run);eq("Exact original activation",p.original_activation,d.activation.data);
  for(const k of ["controller","manifest","workflow"]){eq("Root peer "+k,d.peer.data.subject[k],d[k].pin);eq("Flat release "+k,d.release.data[k],d[k].pin);}
  eq("Control peer status",d.peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE22_CONTROL");eq("Control peer findings",d.peer.data.findings,[]);eq("Frozen control peer",p.frozen.control_peer,d.peer.pin);eq("Frozen release",p.frozen.release,d.release.pin);eq("Frozen activation",p.frozen.activation,d.activation.pin);
  eq("Original parent",p.expected_run.stage,d.activation.data.stage_commit);eq("Original peer",d.activation.data.peer,d.peer.pin);eq("Original release",d.activation.data.release,d.release.pin);eq("Publication checkpoint",d.stage.data.commit,d.origin.publication_checkpoint);eq("Stage readback",p.root_stage_readback,d.stage.pin);eq("Stage status",d.stage.data.status,"ALL_PATHS_MATCH");eq("Stage mismatches",d.stage.data.mismatches,0);
 }
 return {schema:"P196_FINITE196_NATIVE22_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",binding_phase:d.binding_phase,comparisons:checks.length,findings,checks,syntax_only:true,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}
function rootReviewNative22Observer(d,A,priorPeer,origin,H){
 const r=checkNative22Observer(d,H),base=r.comparisons,ck=(label,v)=>r.checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b)),p=d.plan.data;
 eq("prior peer closed",priorPeer.status,"CLOSED_COMPACT_FINITE196_NATIVE21_OBSERVER");
 eq("prior peer whole subject",priorPeer.subject,{source:d.oldSource.pin,plan:d.oldPlan.pin,schema:d.oldSchema.pin});
 eq("prior peer findings",priorPeer.findings,[]);
 eq("current API complete subject",A.subject,{source:d.source.pin,plan:d.plan.pin,schema:d.schema.pin});
 eq("API counts",A.counts,p.counts);eq("API frozen",A.frozen,p.frozen);eq("API original run",A.original_run,p.expected_run);
 eq("API publication checkpoint",A.publication.checkpoint,origin.stage);eq("API actual parent",A.publication.actual_activation_parent,origin.stage);eq("API publication readback",A.publication.stage_readback,d.stage.pin);
 eq("origin exact",{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:p.expected_run.attempt,run_number:p.expected_run.run_number},origin);
 const edits=d.sourceInverse.data.ordered_edits;
 eq("exact11 source substitutions",edits.length,11);
 for(const[i,e]of edits.entries())ck("permitted source substitution "+i,[["NATIVE21","NATIVE22"],["Native21","Native22"],["native21","native22"]].some(([a,b])=>e.before===a&&e.after===b)||(e.before==="const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"&&e.after==="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 ck("no endpoint or native API in observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 ck("exact callable awaited entry",typeof new Function(d.source.raw+";return observeFinite196Native22;")()==="function");
 const allowed=["schema","status","workflow_path","checkpoint_root","frozen","original_activation","expected_run","counts","excluded_source_count","baseline","targets","expected_inputs_verified","expected_restore","input_contract","qualification","prior_actual_authority","root_stage_readback"];
 eq("complete plan key set",Object.keys(p).sort(),Object.keys(d.oldPlan.data).sort());
 for(const k of Object.keys(p))if(!allowed.includes(k))eq("unchanged complete plan field "+k,p[k],d.oldPlan.data[k]);
 eq("current159 original source/type rows",d.providers.data.providers.length,159);
 eq("copy count and bytes",[p.expected_restore.provider_count,p.expected_restore.object_bytes],[159,83752408]);
 eq("current1075 ledger",p.excluded_source_count,1075);
 eq("fixed source/module selection",p.targets.map(x=>[x.module,x.source.git_blob]),[["P196.OriginalMotifEscapeTrace","a33c13f3bbfc9e8ad06f463e53ccf95de9cac552"],["P196.OriginalMotifActualEntryObstruction","1846e2aa5790f1e9002725ce1625bd09feff71b2"],["P196.OriginalMotifDefectSignFlip","678b1b22b877a5b9346fedf92107d5d09971599d"]]);
 eq("type counts",p.targets.map(x=>x.public_type_audit.public_type_count),[2,2,1]);
 eq("no structure projection targets",p.targets.map(x=>x.public_type_audit.structure_field_count),[0,0,0]);
 eq("historical native21 admissions/rejection/uninvoked",[A.inherited.native21_source_and_type_admissions,A.inherited.native21_consumed_sources,A.inherited.native21_rejected_sources,A.inherited.native21_uninvoked_sources],[3,4,d.adoption.data.rejected_sources,d.adoption.data.uninvoked]);
 eq("current prior observer accounting",[A.inherited.native21_observer_invocations,A.inherited.native21_complete_results],[1,1]);
 eq("older native16 distinct",[A.inherited.native16_observer_invocations,A.inherited.native16_complete_results,A.inherited.native16_host_error],[2,1,d.errorHistory.pin]);
 eq("complete original activation",p.original_activation,d.activation.data);
 eq("static author has no actual invocation",A.execution,{actual_observer_invocations_by_author:0,native_invocations:0,endpoint_requests:0,activation_invocations:0,ref_actions:0});
 r.schema="P196_NATIVE22_ROOT_OBSERVER_STATIC_CHECKS_V1";r.comparisons=r.checks.length;r.independent_root_checks=r.comparisons-base;r.findings=r.checks.filter(x=>!x.matched);r.status=r.findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW";return r;
}
