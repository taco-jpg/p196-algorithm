async function(){
 const H=eval(load("RootRecoveryUtilitiesSource")),V=eval("("+load("Root188CreateVerifiedTextBlobFunction")+")"),a=load("Root190D6CachedNativeControlAuthor"),h=load("Root190D6CachedNativeControlHandoff"),checks=[];
 const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y)),pe=(x,y)=>(x.git_blob||x.git_blob_sha)===(y.git_blob||y.git_blob_sha)&&x.bytes===y.bytes&&x.sha256===y.sha256,C=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Error(check)};
 C("Frozen author100 and protected13 closed",a.checks.length===100&&a.checks.every(x=>x.pass)&&a.failed.length===0&&a.protected_running_fixed3.checks.length===13&&a.protected_running_fixed3.checks.every(x=>x.pass));
 for(const key of ["plan","workflow","bootstrap"]){C("Complete current "+key+" bytes",pe(H.textPin(a.current[key].complete),h[key].pin)&&pe(a.current[key].artifact.pin,h[key].pin));}
 for(const key of ["controller","gate","restore514","cache_index"]){C("Complete bound "+key+" bytes",pe(H.textPin(a.current[key].complete),a.current[key].pin));}
 for(const key of ["old_plan","old_workflow","old_bootstrap"]){C("Exact actual failed-D6 baseline "+key,pe(H.textPin(a.baseline[key].complete),a.baseline[key].pin));}
 const old=JSON.parse(a.baseline.old_plan.complete),plan=JSON.parse(a.current.plan.complete),inverse=a.complete_whole_inverses;
 C("Exactly seven declared plan-field changes",eq(inverse.plan_fields.map(x=>x.field),["restore_plan","restored_modules","restored_files","restored_bytes","controller","activation_preflight","restore_cache"]));
 const reverted=JSON.parse(a.current.plan.complete);
 for(const d of inverse.plan_fields){C("Exact plan delta "+d.field,eq(reverted[d.field],d.new_value)&&(Object.hasOwn(old,d.field)===d.old_present)&&(!d.old_present||eq(old[d.field],d.old_value)));if(d.old_present)reverted[d.field]=d.old_value;else delete reverted[d.field];}
 C("Whole original plan restored byte-exactly",JSON.stringify(reverted,null,2)+"\n"===a.baseline.old_plan.complete);
 const undo=(text,changes)=>{let s=text;for(const d of [...changes].reverse()){if(s.split(d.new).length-1!==d.count)throw Error("text replacement multiplicity");s=s.replace(d.new,d.old);}return s;};
 C("Whole bootstrap inverse exact",inverse.bootstrap.length===1&&undo(a.current.bootstrap.complete,inverse.bootstrap)===a.baseline.old_bootstrap.complete);
 C("Whole workflow inverse exact",inverse.workflow.length===2&&undo(a.current.workflow.complete,inverse.workflow)===a.baseline.old_workflow.complete);
 C("Same exact one unattempted D6 target",eq(plan.groups,old.groups)&&Object.keys(plan.groups).length===1&&plan.groups.d6first1088.length===1&&pe(plan.groups.d6first1088[0].source_pin,h.source.pin)&&plan.activation_preflight.actual_failed_probe.native==="SKIPPED");
 C("Same original gate runtime axioms and per-proof budgets",eq(plan.gate,old.gate)&&eq(plan.runtime,old.runtime)&&eq(plan.allowed_axioms,old.allowed_axioms)&&eq(plan.limits,old.limits)&&plan.accepted_old_compile===0&&plan.accepted_old_replay===0&&plan.original_artifact_requests===0);
 C("Closed selected514/cache33/Controller02 identities",pe(plan.restore_plan,h.restore)&&pe(plan.restore_cache,h.cache)&&pe(plan.controller,h.controller)&&pe(plan.gate,h.gate)&&pe(plan.controller,load("Root190CacheController02Pin"))&&pe(plan.restore_cache,load("Root190D6CacheIndexPin"))&&plan.restored_modules===514&&plan.restored_files===1028&&plan.restored_bytes===512082051);
 const r=JSON.parse(a.current.restore514.complete);
 C("Exact restored counts and no candidate restored",r.module_count===514&&r.file_count===1028&&r.total_bytes===512082051&&r.files.length===1028&&r.files.every(x=>x.module!==h.source.module));
 const pinsLine=a.current.bootstrap.complete.split("\n").find(x=>x.startsWith("CONTROL_PINS_JSON=r'''"));
 C("One exact bootstrap pinned-control literal",!!pinsLine&&a.current.bootstrap.complete.split("CONTROL_PINS_JSON=r'''").length===2);
 const controls=JSON.parse(pinsLine.slice("CONTROL_PINS_JSON=r'''".length,-3));
 C("Bootstrap plan/controller/gate fully bound",pe(controls["plan.json"],h.plan.pin)&&pe(controls["controller.py"],h.controller)&&pe(controls["gate.py"],h.gate));
 C("Workflow embeds bound plan and unchanged independent group",a.current.workflow.complete.includes("P196_PLAN_SHA256: '"+h.plan.pin.sha256+"'")&&a.current.workflow.complete.includes(pinsLine)&&a.current.workflow.complete.includes("group: e8-root190-d6-first1088-exclusive")&&a.current.workflow.complete.includes("cancel-in-progress: false")&&!a.current.workflow.complete.includes("prefixtransport01"));
 const active=load("Root190CurrentHostedControls");
 C("Still-current fixed3 control identities protected",pe(active.plan,h.protected_fixed3.fixed3_plan)&&pe(active.workflow,h.protected_fixed3.fixed3_workflow)&&pe(active.bootstrap,h.protected_fixed3.fixed3_bootstrap));
 const peer=load("Root190D6CacheProductionPeer87");
 C("Closed production87 reused without native repetition",peer.independent_results.passed===87&&peer.independent_results.failed.length===0&&peer.independent_results.checks.every(x=>x.pass)&&peer.actual_native_calls===0&&peer.accepted_proof_replays===0);
 C("Cache source peer and import projection pinned to admitted evidence",pe(h.prior_closed_reviews.cache_source,load("Root190CacheControllerPeer72Pin"))&&pe(h.prior_closed_reviews.projection,load("Root190D6CacheImportPeer3075Pin"))&&pe(h.prior_closed_reviews.production,load("Root190D6CacheProductionPeer87Pin")));
 C("Partial99 excluded from selected controls",!a.current.plan.complete.includes("7e56048e1f926c2bc4f4beca4273748c5ab0980f")&&!a.current.plan.complete.includes("00ffd2fa372c0568f09e0ca39248a8d95f23f712"));
 const report={schema:"p196.root190.cached-D6-control-composition.v1",status:"ROOT_ADOPTED_EXACT_D6_CACHED_CONTROL_COMPOSITION",checks,check_count:checks.length,author:load("Root190D6CachedNativeControlAuthorPin"),handoff:load("Root190D6CachedNativeControlHandoffPin"),source:h.source,current_controls:{plan:h.plan.pin,workflow:h.workflow.pin,bootstrap:h.bootstrap.pin,controller:h.controller,gate:h.gate},restore:h.restore,cache:h.cache,prior_reviews:h.prior_closed_reviews,protected_running_fixed3:h.protected_fixed3,prior_failed_native:"SKIPPED",native_acceptance:"NONE",old_compile:0,old_replay:0,original_artifact_requests:0,per_proof_limits_unchanged:true,quotas_unchanged:true,partial99_excluded:true,P196:"UNRESOLVED"};
 const pin=await V(JSON.stringify(report,null,2)+"\n","Root190D6CachedRootComposition");
 for(const key of ["plan","workflow","bootstrap"]){const k="Root190D6CachedSelected"+key[0].toUpperCase()+key.slice(1);store(k+"Text",a.current[key].complete);store(k+"Pin",h[key].pin);store(k,key==="plan"?plan:a.current[key].complete);}
 return{report:pin,checks:checks.length,current_controls:report.current_controls,new_native_calls:0};
}
