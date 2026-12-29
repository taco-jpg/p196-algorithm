function checkRequired10ConcreteCore(load){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(label,value)=>{checks.push({label,pass:!!value});};
 const base=load("required10_base_caller"),cur=load("required10_new_caller"),i=load("required10_input"),cfg=load("required10_config");
 const engine=eval("("+load("required10_json_engine_text")+")")();
 for(const [oldKey,newKey,deltaKey]of [
 ["required10_base_copy_plan","required10_new_copy_plan","required10_copy_plan_delta"],
 ["required10_base_plan","required10_new_plan","required10_plan_delta"],
 ["required10_base_caller","required10_new_caller","required10_caller_delta"]
 ]){
  const old=load(oldKey),now=load(newKey),d=load(deltaKey);
  ck(newKey+" exact forward",eq(engine.apply(old,d),now));
  ck(newKey+" exact inverse",JSON.stringify(engine.apply(now,d,true),null,2)+"\n"===load(oldKey+"_text"));
  ck(newKey+" current pin",eq(d.current,load(newKey+"_identity")));
  ck(newKey+" baseline pin",eq(d.baseline,load(oldKey+"_identity")));
 }
 ck("exact current branch and native parent",cur.branch===cfg.branch&&cur.parent_commit===cfg.parent);
 ck("accepted439 module count",Object.keys(cur.modules).length===439&&cur.verified_dependency_count===439);
 ck("all438 prior module records literal",Object.keys(base.modules).every(n=>eq(cur.modules[n],base.modules[n])));
 const admitted=load("required10_admission_update").exact_admitted_entry.document.modules;
 ck("sole new admitted module exact",Object.keys(admitted).length===1&&Object.keys(cur.modules).filter(n=>!(n in base.modules)).length===1&&Object.entries(admitted).every(([n,r])=>eq(cur.modules[n],r)));
 ck("all41 previous copy groups literal",cur.accepted_after322_groups.length===42&&base.accepted_after322_groups.every((g,k)=>eq(g,cur.accepted_after322_groups[k])));
 ck("new prefix1 copy group exact",eq(cur.accepted_after322_groups[41],i.new_copy_group.body));
 ck("exact439 selected projection",eq(cur.accepted_context,cfg.selected_context));
 ck("exact base438 projection",eq(cur.base438_context,cfg.base438_context));
 ck("exact1068 staged file map",Object.keys(cur.files).length===1068&&eq(cur.files,i.metadata.STAGED_FILES.current.body.files));
 ck("all1058 accepted files unchanged in staging",Object.keys(i.adopted_context.files).length===1058&&Object.entries(i.adopted_context.files).every(([p,r])=>eq(cur.files[p],r)));
 ck("exact10 target order",cur.target_order.length===10&&eq(cur.target_order,i.metadata.TARGET_SPEC.current.body.source_order));
 ck("exact10 target dictionary",Object.keys(cur.targets).length===10&&eq(cur.targets,i.metadata.TARGET_SPEC.current.body.targets));
 ck("exact12 audit selectors",cur.target_order.reduce((n,m)=>n+cur.targets[m].endpoints.length,0)===12);
 ck("old indices1..10 preserved in order",eq(cur.target_order,base.target_order.slice(1,11)));
 ck("admitted target0 outside new compilation",!cur.target_order.includes(base.target_order[0])&&!!cur.modules[base.target_order[0]]);
 ck("other5 draft targets preserved outside scope",base.target_order.slice(11).length===5&&base.target_order.slice(11).every(n=>!cur.target_order.includes(n)));
 ck("nine untouched target records literal",cur.target_order.slice(1).every(n=>eq(cur.targets[n],base.targets[n])));
 ck("first target source is reviewed SOURCE02",cur.targets[cur.target_order[0]].source_blob===i.source.current.blob&&cur.targets[cur.target_order[0]].source_sha256===i.source.current.sha256);
 ck("frozen244 accepted dependencies",cur.target_reachable_project_dependency_count===244&&cur.target_reachable_project_dependencies.length===244&&eq(cur.target_reachable_project_dependencies,i.metadata.IMPORT_CLOSURE.current.body.accepted_project_dependencies));
 ck("all11924 baseline public pins literal",Object.keys(base.public_files).length===11924&&Object.entries(base.public_files).every(([p,r])=>eq(cur.public_files[p],r)));
 for(const r of load("required10_new_public_rows"))ck("exact new public alias "+r.path,eq(cur.public_files[r.path],{sha256:r.sha256,bytes:r.bytes}));
 ck("both inventory aliases same frozen blob",["SOURCE_INVENTORY.json","INVENTORY.json"].every(n=>eq(cur.public_files[cfg.package+"/"+n],{sha256:i.metadata.SOURCE_INVENTORY.current.pin.sha256,bytes:i.metadata.SOURCE_INVENTORY.current.pin.bytes})));
 ck("new copy plan counts439/1058/10/12",(()=>{const c=load("required10_new_copy_plan").counts;return c.accepted_modules===439&&c.accepted_files===1058&&c.targets===10&&c.audits===12&&c.prior_selected_modules===438&&c.prior_selected_files===1056;})());
 ck("current PLAN operative10/12",(()=>{const p=load("required10_new_plan");return p.counts.targets===10&&p.counts.audits===12&&p.limits.exact_current_publication_targets===10&&p.limits.exact_current_endpoint_audits===12&&p.publication.emitted_selected_count===10;})());
 ck("CPU/wall/memory/thread unchanged",["cpu_seconds","wall_seconds","address_space_bytes","threads","object_limit_bytes","default_metadata_limit","exact_caller_limit"].every(k=>load("required10_new_plan").limits[k]===load("required10_base_plan").limits[k]));
 ck("original Fresh16 helper and envelope exact",eq(cur.original_fresh16_inputs_api,i.new_copy_group.body.original_publication_helper)&&eq(cur.original_fresh16_caller_envelope,i.new_copy_group.body.original_caller_envelope));
 ck("historical16/21 dispatch is one accepted pair",(()=>{const d=load("required10_original16_dispatch");return d.original_targets===16&&d.original_audits===21&&d.selected_pairs===1&&d.original_slots_permanently_closed===true;})());
 ck("current publication helper exact",eq(cur.publication_helper,i.programs.publication_helper.current.pin));
 ck("current wrapper and gate exact",eq(cur.restoration_helper,i.programs.wrapper.current.pin)&&cur.controller_sha256===i.programs.gate.current.pin.sha256);
 ck("all previous interrupted metadata literal",eq(cur.interrupted_native_attempts,base.interrupted_native_attempts));
 ck("caller limit32MiB unchanged",load("required10_new_caller_identity").bytes<=32*1024**2&&load("required10_new_plan").limits.exact_caller_limit===32*1024**2);
 ck("COPY_PLAN ordinary8MiB",load("required10_new_copy_plan_identity").bytes<=8*1024**2);
 ck("no current native/ref authority",load("required10_new_plan").ref_created===false&&load("required10_new_plan").guard_created===false);
 return{schema:"p196.required10.concrete-core-author-checks.v1",checks,count:checks.length,pass:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),old_checker_replays:0,proof_native_original_calls:0};
}