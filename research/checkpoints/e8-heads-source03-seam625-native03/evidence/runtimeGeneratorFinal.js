function buildHeadsNative03Checkout(old,config,outer,pins,paths,frozenPlan){
 const priorDir="research/ci/e8_heads_source02_seam625_native02_v1",priorWF=".github/workflows/research-e8-heads-source02-seam625-native02.yml";
 const names={"run_native.py":"wrapper","wrapper_plan.json":"outer","pack_native.py":"packer","reassemble_seam625.py":"assembler","restore_seam625.py":"transport","display_original_failed_target_logs.py":"diagnostic"};
 const rows=old.rows.map(q=>{
  const r=JSON.parse(JSON.stringify(q));
  if(r.path===priorWF){r.path=config.workflow;r.pin=pins.workflow;r.authority="CURRENT_EXACT_ORDINARY";}
  else if(r.path.startsWith(priorDir+"/")){
   const rel=r.path.slice(priorDir.length+1);
   if(rel.startsWith("assets/")){
    const kind=rel.endsWith(".bundle")?"bundle":"freeze",a=outer.scope.runtime_source_materialization.aliases.find(z=>kind==="bundle"?z.opaque:!z.opaque);
    Object.assign(r,JSON.parse(JSON.stringify(a)));r.authority=kind==="bundle"?"ACTUAL_SOURCE03_OPAQUE_BUNDLE_ALIAS":"ACTUAL_SOURCE03_FREEZE_RECEIPT_ALIAS";
   }else {if(!names[rel])throw Error("unknown current control "+rel);r.path=config.control_directory+"/"+rel;r.pin=pins[names[rel]];r.authority="CURRENT_EXACT_ORDINARY";}
  }
  return r;
 }).sort((a,z)=>a.path.localeCompare(z.path));
 if(rows.length!==106||new Set(rows.map(r=>r.path)).size!==106)throw Error("checkout count");
 if(JSON.stringify(rows.map(r=>r.path).sort())!==JSON.stringify([...paths].sort()))throw Error("workflow checkout mismatch");
 return{
 schema:"p196.e8-heads-source03-seam625-native03-complete-runtime-checkout.v1",status:"FROZEN_EXACT_DECLARED_CHECKOUT_PENDING_CANDIDATE_VERIFICATION",
 fixed_parent:config.fixed_parent,workflow:config.workflow,checkout_path_count:106,current_paths:9,inherited_paths:97,rows,
 opaque_body_reads:0,original_acquisitions:0,LOCAL_remote_GET:0,
 actual_source_graft:config.original_graft,
 source_bundle_direct_alias:outer.scope.runtime_source_materialization.aliases.find(z=>z.opaque),
 frozen_source_helper_installations:frozenPlan.heads_source03_seam625_staging.source_control_installations,
 scope:"Only exact ordinary control texts are read. All opaque source bundle and archive parts retain admitted metadata identities. The complete original SOURCE03 subtree is grafted exactly; all nine source helper installations are bound separately to the admitted frozen plan."
 };
}
