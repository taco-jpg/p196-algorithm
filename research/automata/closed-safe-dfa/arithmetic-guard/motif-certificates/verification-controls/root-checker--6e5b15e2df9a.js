function checkNative26Observer(d,H){
 const checks=[],findings=[];const ck=(label,matched)=>{checks.push({label,matched:!!matched});if(!matched)findings.push(label);},eq=(l,a,b)=>ck(l,H.equal(a,b));
 for(const[k,w]of Object.entries(d.documents))eq("Whole bytes "+k,H.textPin(w.raw),w.pin);
 const p=d.plan.data,m=d.manifest.data,s=d.schema.data,old=d.oldPlan.data,c=d.zeroEntry.data;
 function inv(n,w,a,b){eq(n+" old bytes",w.before_utf8,a);eq(n+" new bytes",w.after_utf8,b);eq(n+" old pin",w.before,H.textPin(a));eq(n+" new pin",w.after,H.textPin(b));let f=a;for(const e of w.ordered_edits){eq(n+" forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(n+" whole forward",f,b);let r=b;for(const e of [...w.ordered_edits].reverse()){eq(n+" reverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(n+" whole reverse",r,a);}
 inv("Source",d.sourceInverse.data,d.oldSource.raw,d.source.raw);inv("Plan",d.planInverse.data,d.oldPlan.raw,d.plan.raw);inv("Schema",d.schemaInverse.data,d.oldSchema.raw,d.schema.raw);
 eq("Eleven identity-only source regions",d.sourceInverse.data.ordered_edits.length,11);
 eq("Entire actual gate literal",d.source.raw.replaceAll("NATIVE26","NATIVE25").replaceAll("Native26","Native25").replaceAll("native26","native25").replace("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";","const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"),d.oldSource.raw);
 ck("Syntax only",(()=>{try{new Function(d.source.raw);return true;}catch{return false;}})());
 eq("Current plan schema",p.schema,"P196_FINITE196_NATIVE26_OBSERVER_PLAN_V1");eq("Same five complete target tuples",p.targets,old.targets);eq("Manifest target tuples",p.targets,m.build_order);eq("Counts",p.counts,m.counts);eq("Same frozen counts",p.counts,old.counts);eq("Full baseline",p.baseline,m.baseline);
 for(const k of ["controller","manifest","workflow"]){eq("Frozen "+k,p.frozen[k],d[k].pin);eq("Activation "+k,p.original_activation[k],d[k].pin);}
 for(const k of ["expected_runtime","allowed_axioms","official_sdk_modules","limits","execution","historical_native11_pre_entry","held_base_safety_actual_authority"])eq("Literal contract "+k,p[k],old[k]);
 eq("Manifest limits",p.limits,m.limits);eq("Manifest SDK",p.official_sdk_modules,m.official_sdk_modules);eq("Manifest archive",p.expected_runtime.archive,m.runtime.archive);eq("Manifest executable",p.expected_runtime.executable,m.runtime.executable);
 eq("Same consumption count",p.excluded_source_count,old.excluded_source_count);eq("Current1084",d.current.data.count,1084);eq("Consumption length",d.current.data.excluded_source_ids.length,1084);eq("Consumption uniqueness",new Set(d.current.data.excluded_source_ids).size,1084);eq("Current pin",p.baseline.current1084,d.current.pin);eq("Providers pin",p.baseline.actual164,d.providers.pin);
 const rows=d.providers.data.providers.map(q=>({module:q.module,source:q.source,object:q.object,imports:q.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in q).map(k=>[k,q[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0}));
 eq("All164 old projections literal",rows,old.expected_restore.providers);eq("164 projection count",rows.length,164);
 for(let i=0;i<rows.length;i++)eq("Exact current provider projection "+i,p.expected_restore.providers[i],rows[i]);
 eq("Complete restore contract",p.expected_restore,{...old.expected_restore,authority:m.baseline});eq("Object byte total",rows.reduce((n,q)=>n+q.object.bytes,0),84910496);
 eq("Complete input receipt contract",p.expected_inputs_verified,{...old.expected_inputs_verified,manifest:d.manifest.pin,baseline:m.baseline});
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i];eq("Fixed index "+i,t.index,i);eq("Ordered audits "+i,t.audits,t.public_type_audit.audits);eq("Structure fields "+i,t.public_type_audit.structure_field_count,0);ck("Still unconsumed source "+i,!d.current.data.excluded_source_ids.includes(t.source.git_blob));eq("Prior explicit uninvoked tuple "+i,{index:c.source_dispositions[i].index,module:c.source_dispositions[i].module,source:c.source_dispositions[i].source,status:c.source_dispositions[i].status,consumed:c.source_dispositions[i].consumed},{index:i,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",consumed:false});}
 eq("Source bytes",p.targets.reduce((n,t)=>n+t.source.bytes,0),70465);eq("Driver bytes",p.targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),6728);eq("Type count",p.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),12);eq("Audit count",p.targets.reduce((n,t)=>n+t.audits.length,0),12);
 for(const k of Object.keys(old.prior_actual_authority))eq("Literal Native24 and older authority "+k,p.prior_actual_authority[k],old.prior_actual_authority[k]);
 eq("Only separate zero-entry history added",Object.keys(p.prior_actual_authority).filter(k=>!(k in old.prior_actual_authority)),["native25_zero_entry_history"]);
 eq("Exact separate zero-entry history",p.prior_actual_authority.native25_zero_entry_history,{closure:d.zeroEntry.pin,observation:c.observation,observer_peer:c.observer_peer,observer_receipt:c.observer_receipt,member_readback:c.member_readback,physical_checkpoint:c.physical_checkpoint,physical_readback:c.physical_readback,counts:c.counts,execution:c.execution,source_dispositions:c.source_dispositions,unchanged_authority:c.unchanged_authority,new_adoption_created:false});
 eq("Prior zero-entry status",c.status,"ROOT_CLOSED_ORIGINAL_TRANSPORT_FAILURE_ZERO_SOURCE_ENTRY");eq("Prior zero-entry findings",c.findings,[]);eq("Prior zero-entry exact counts",c.counts,{selected_sources:5,consumed_sources:0,source_compiler_invocations:0,imported_type_compiler_invocations:0,admitted_sources:0,rejected_sources:0,explicit_uninvoked_sources:5,unresolved_sources:0,original_members:12,original_member_bytes:146979});
 eq("Zero-entry baseline pin",p.baseline.native25_zero_entry_closure,d.zeroEntry.pin);eq("Zero-entry authority unchanged",c.unchanged_authority,{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin});eq("No Native25 adopter",c.execution.actual_adopter_invocations,0);
 eq("Current provider ratification",d.ratification.data.providers,d.providers.pin);eq("Current ledger ratification",d.ratification.data.current,d.current.pin);eq("Current adoption ratification",d.ratification.data.adoption,d.adoption.pin);eq("Native24 retained recovery2/2/1",[d.ratification.data.execution.actual_adopter_invocations,d.ratification.data.execution.complete_adopter_results,d.ratification.data.execution.distinct_adopter_results],[2,2,1]);
 eq("No invented Native25 adoption",Object.keys(p.baseline).filter(k=>k==="native25_adoption"),[]);
 eq("Schema source",s.source,d.source.pin);eq("Schema plan",s.plan,d.plan.pin);eq("Schema counts",s.counts,p.counts);eq("Current entry","await observeFinite196Native26(planRaw,input,readMember)",s.entry_point);
 for(const[k,q]of [["run_id","id"],["job_id","job_id"],["head","head"]])eq("Schema origin "+k,s.root_custody[k],p.expected_run[q]);
 for(const k of ["outcomes","admission_contract","partial_contract","activation_encoding","jobs_metadata_contract","historical_native11_pre_entry","held_base_safety_actual_authority","execution","official_sdk_modules"])eq("Literal schema "+k,s[k],d.oldSchema.data[k]);
 for(const k of ["field","expected","other_receipt_fields","current_order"])eq("Literal dynamic structure contract "+k,s.structure_projection_count_contract[k],d.oldSchema.data.structure_projection_count_contract[k]);
 eq("Current structure source",s.structure_projection_count_contract.source,"exact frozen Native26 manifest");
 for(const k of ["hash_helper","jobs_wrapper"])eq("Literal correction "+k,s.inherited_corrections[k],d.oldSchema.data.inherited_corrections[k]);
 eq("No inferred current outcomes",Object.keys(p).filter(k=>/admitted_candidates|source_dispositions|current_partition/.test(k)),[]);
 if(d.binding_phase==="UNBOUND"){
  eq("Unbound status",p.status,"PREPARATION_ONLY_ROOT_ACTIVATION_AND_ORIGINAL_RUNTIME_IDENTITIES_UNBOUND");const paths=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.job_id","expected_run.head","expected_run.stage","root_stage_readback"];eq("Explicit placeholders",p.unbound_fields,paths);for(const path of paths)eq("Unbound "+path,path.split(".").reduce((v,k)=>v[k],p),null);
 }else{
  eq("Bound status",p.status,"FROZEN_CURRENT_NATIVE26_ORIGINAL_IDENTITIES_COMPLETE_TERMINAL_EVIDENCE_PENDING");eq("No placeholders",p.unbound_fields,[]);eq("Exact original run",p.expected_run,d.origin.expected_run);eq("Exact original activation",p.original_activation,d.activation.data);
  for(const k of ["controller","manifest","workflow"]){eq("Current Root peer "+k,d.peer.data.subject[k],d[k].pin);eq("Exact flat release "+k,d.release.data[k],d[k].pin);}
  eq("Root control peer status",d.peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE26_CONTROL");eq("Root peer findings",d.peer.data.findings,[]);eq("Frozen Root peer",p.frozen.control_peer,d.peer.pin);eq("Frozen release",p.frozen.release,d.release.pin);eq("Frozen activation",p.frozen.activation,d.activation.pin);
  eq("Actual activation parent",p.expected_run.stage,d.activation.data.stage_commit);eq("Activation peer",d.activation.data.peer,d.peer.pin);eq("Activation release",d.activation.data.release,d.release.pin);eq("Publication checkpoint",d.stage.data.commit,d.origin.publication_checkpoint);eq("Publication readback",p.root_stage_readback,d.stage.pin);eq("Publication status",d.stage.data.status,"ALL_PATHS_MATCH");eq("Publication mismatches",d.stage.data.mismatches,0);
 }
 return{schema:"P196_FINITE196_NATIVE26_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",binding_phase:d.binding_phase,comparisons:checks.length,findings,checks,syntax_only:true,actual_observer_invocations:0,native_invocations:0,synthetic_replays:0};
}
function rootReviewNative26Observer(d,A,priorPeer,H){
 const r=checkNative26Observer(d,H),base=r.comparisons,ck=(label,v)=>r.checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b)),p=d.plan.data,o=d.origin;
 eq("prior peer closed",priorPeer.status,"CLOSED_COMPACT_FINITE196_NATIVE25_OBSERVER");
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
 for(const [i,e]of edits.entries())ck("permitted source substitution "+i,[["NATIVE25","NATIVE26"],["Native25","Native26"],["native25","native26"]].some(([a,b])=>e.before===a&&e.after===b)||(e.before==="const EXPECTED_PLAN="+JSON.stringify(d.oldPlan.pin)+";"&&e.after==="const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 ck("no endpoint or native API in observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 ck("exact callable awaited entry",typeof new Function(d.source.raw+";return observeFinite196Native26;")()==="function");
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
 eq("separate zero-entry whole history",A.inherited.native25_zero_entry_history,p.prior_actual_authority.native25_zero_entry_history);
 eq("zero-entry closure pin",A.inherited.native25_zero_entry_history.closure,d.zeroEntry.pin);
 eq("zero-entry actual observer prior",A.inherited.native25_zero_entry_history.observer_peer,H.textPin(JSON.stringify(priorPeer,null,2)+"\n"));
 eq("zero-entry no data adoption",A.inherited.native25_zero_entry_history.execution.actual_adopter_invocations,0);
 eq("retained actual Native24 adoption",A.baseline.adoption,d.adoption.pin);
 eq("preactivation checkpoint attempts",A.publication.checkpoint_staging_attempts,2);
 eq("exact current successful parent",p.expected_run.stage,"d674350ef656751491498e0747d6feb8f8862fd9");
 r.schema="P196_NATIVE26_ROOT_OBSERVER_STATIC_CHECKS_V1";r.comparisons=r.checks.length;r.independent_root_checks=r.comparisons-base;r.findings=r.checks.filter(x=>!x.matched);r.status=r.findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW";return r;
}
