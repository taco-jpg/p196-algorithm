function checkSelectedDisabled646(I,H){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
 const equal=(a,b)=>stable(a)===stable(b),R=I.refs;
 for(const [name,row] of Object.entries(R))add("Complete exact input "+name,equal(H.pin(row.body),row.pin));
 const P=JSON.parse(R.SelectedDisabledPlan.body),D=JSON.parse(R.DraftPlan.body),O=JSON.parse(R.OriginalPlan.body),X=JSON.parse(R.SelectedDelta.body);
 let forward=JSON.parse(R.DraftPlan.body);for(const e of X.plan.changes){add("Prior changed field "+e.key,equal(forward[e.key],e.before));forward[e.key]=e.after;}
 add("Complete plan forward literal",JSON.stringify(forward,null,2)+"\n"===R.SelectedDisabledPlan.body);
 let inverse=JSON.parse(R.SelectedDisabledPlan.body);for(const e of X.plan.changes){add("Selected changed field "+e.key,equal(inverse[e.key],e.after));inverse[e.key]=e.before;}
 add("Complete plan inverse literal",JSON.stringify(inverse,null,2)+"\n"===R.DraftPlan.body);
 add("Only five metadata fields",equal(X.plan.changes.map(e=>e.key).sort(),["fresh","original_attempt","qualification","status","unresolved"]));
 add("Controller only plan hash forward",R.DraftController.body.replace(X.controller.from,X.controller.to)===R.SelectedDisabledController.body);
 add("Controller only plan hash inverse",R.SelectedDisabledController.body.replace(X.controller.to,X.controller.from)===R.DraftController.body);
 add("Workflow only controller hash forward",R.DraftWorkflow.body.replace(X.workflow.from,X.workflow.to)===R.SelectedDisabledWorkflow.body);
 add("Workflow only controller hash inverse",R.SelectedDisabledWorkflow.body.replace(X.workflow.to,X.workflow.from)===R.DraftWorkflow.body);
 const oldA=JSON.parse(R.DraftActivation.body),A=JSON.parse(R.SelectedDisabledActivation.body);
 const Acopy=JSON.parse(R.SelectedDisabledActivation.body);for(const k of ["controller","plan","workflow"])Acopy[k]=oldA[k];
 add("Template whole three-pin inverse",JSON.stringify(Acopy,null,2)+"\n"===R.DraftActivation.body);
 add("Template has no selected stage or review",A.stage_commit===null&&A.independent_control_review===null&&A.status==="DISABLED_ROOT_SELECTION_REQUIRED");
 add("Execution remains disabled",P.execution.authorized===false&&P.status==="SELECTED_DISABLED_HOSTED646137_RECEIPT_REPAIR");
 for(const key of ["execution","original","original_artifact","original_scope","roots","hydration_limits","preflight","receipt_schema_preflight","terminal_diagnostics","historical_frozen_authority"])add("Literal existing envelope contract "+key,equal(P[key],D[key]));
 add("Fresh guard exact old scope",equal(P.fresh.guard,O.fresh.guard)&&P.fresh.guard.git_blob==="d6006b69c79c2fb1a92e63be6fd90b867f0d27a4"&&P.fresh.status==="SELECTED_GUARD8_CLOSED");
 add("Fresh adapter exactly proposed regression successor",equal(P.fresh.adapter,P.receipt_schema_preflight.files[3].pin)&&P.fresh.adapter.git_blob==="8b3a468a117831a25770905fcc98a515a361454f");
 add("Selected config pointer exact",equal(P.fresh.config,R.SelectedConfig.pin));
 add("Selected input-map pointer exact",equal(P.fresh.input_map_reference,R.SelectedMap.pin));
 add("Selected rebind pointer exact",equal(P.fresh.expected_rebind,R.SelectedRebind.pin));
 add("Repair peer binds selected source",JSON.parse(R.RepairedAdapterPeerReport.body).subjects.new646.git_blob===P.fresh.adapter.git_blob&&JSON.parse(R.RepairedAdapterPeerReport.body).failed===0);
 add("Independent repaired adapter report exact",equal(P.fresh.independent_adapter_peer,R.RepairedAdapterPeerReport.pin));
 const oldCfg=JSON.parse(R.FrozenConfig.body),cfg=JSON.parse(R.SelectedConfig.body);
 const cfgInverse=JSON.parse(R.SelectedConfig.body);cfgInverse.adapter_pin=oldCfg.adapter_pin;
 add("Config only adapter JSON field",equal(cfgInverse,oldCfg));
 add("Config exact whole-text inverse",JSON.stringify(cfgInverse,null,2)+"\n"===R.FrozenConfig.body);
 add("Config selected adapter matches",equal(cfg.adapter_pin,P.fresh.adapter));
 const oldM=JSON.parse(R.FrozenMap.body),M=JSON.parse(R.SelectedMap.body);
 add("Both maps have67 rows",oldM.files.length===67&&M.files.length===67&&P.fresh.files.length===67);
 const changed=[];for(let i=0;i<M.files.length;i++){
   const a=oldM.files[i],b=M.files[i];
   add("Map path/role literal "+i,a.path===b.path&&a.role===b.role);
   if(!equal(a,b))changed.push(b.path);
   const f=P.fresh.files[i];
   add("Envelope exact mapped row "+i,f.path===b.path&&equal(f.pin,b.pin)&&f.original_role===b.role&&f.operation===O.fresh.files[i].operation&&f.permissions===O.fresh.files[i].permissions);
 }
 add("Exactly adapter/config map rows changed",equal(changed,["controls/local_singleton_fresh.py","CONFIG.local.json"]));
 const mapInverse=JSON.parse(R.SelectedMap.body);mapInverse.files[0]=oldM.files[0];mapInverse.files[1]=oldM.files[1];
 add("Map exact whole-text inverse",JSON.stringify(mapInverse,null,2)+"\n"===R.FrozenMap.body);
 add("65 envelope rows literal",P.fresh.files.filter((row,i)=>JSON.stringify(row)===JSON.stringify(O.fresh.files[i])).length===65);
 const oldB=JSON.parse(R.FrozenRebind.body),B=JSON.parse(R.SelectedRebind.body);
 const bInverse=JSON.parse(R.SelectedRebind.body);bInverse.fresh_adapter=oldB.fresh_adapter;bInverse.fresh_config=oldB.fresh_config;
 add("Rebind only adapter/config fields",equal(bInverse,oldB));
 add("Rebind exact whole-text inverse",JSON.stringify(bInverse,null,2)+"\n"===R.FrozenRebind.body);
 add("Rebind tuple exact",equal(B.fresh_adapter,P.fresh.adapter)&&equal(B.fresh_config,P.fresh.config)&&equal(B.fresh_guard,P.fresh.guard));
 add("Rebind unchanged source646",B.source==="646137d668645465989a23a11863737669216e09"&&B.native_actions===0&&B.provider_builds===0&&B.provider_replays===0);
 const adoption=JSON.parse(R.OriginalAdoption.body);
 add("Root adoption exact pointer",equal(P.original_attempt.adoption,R.OriginalAdoption.pin)&&equal(P.fresh.original_attempt_adoption,R.OriginalAdoption.pin));
 add("Root adoption35/0 original UNENTERED",adoption.checked===35&&adoption.failed===0&&adoption.status==="ORIGINAL_REBIND_FAILED_SOURCE_UNENTERED"&&adoption.observed.source_consumed===false&&adoption.observed.Lean_calls===0);
 add("Selected plan retains original failed attempt",P.original_attempt.run===52965083554&&P.original_attempt.source_consumption==="UNENTERED");
 add("Regression still359 and original14",P.receipt_schema_preflight.check_count===359&&P.preflight.test_count===14);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"P196_DISABLED_HOSTED646_SELECTED_AUTHORITY_CHECK_RESULT_V1",status:failed.length?"FAIL":"PASS_EXACT_SELECTED_METADATA_DELTA_DISABLED",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
  provider_or_runtime_acquisition:0,artifact_or_log_acquisition:0,python:0,native:0,activation_or_ref_mutations:0};
}
return checkSelectedDisabled646;
