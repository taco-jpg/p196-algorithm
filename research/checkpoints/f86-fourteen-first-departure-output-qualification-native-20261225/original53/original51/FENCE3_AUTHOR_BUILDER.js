function buildFence3Core(baseFiles,baseRows,cfg,raw,H,checkerText) {
 const F={...baseFiles},R=JSON.parse(JSON.stringify(baseRows)),J=x=>JSON.stringify(x,null,2)+"\n";
 const put=(p,s)=>{F[p]=s;R[p]={path:p,mode:"100644",...H.pins(s)};};
 const modified=["ACTUAL_NATIVE_CLAIM.json","AUTHOR_BASELINE_BINDINGS.json","AUTHOR_DATA_CHECKER.js","AUTHOR_DATA_INPUT_RECIPE.json","BODY_BINDINGS.json","BUILD_INPUT_LOCATORS.json","CHANGE_INVENTORY.json","CONFIG_DELTA.json","CONTROLLER_DELTA.json","CONTROL_REVIEW_REQUIREMENTS.json","DATA_REPRODUCTION.md","PIN_EXPORT_DATA_MODEL.json","PREFLIGHT_ADAPTER.py.txt","READINESS.json","SOURCE_MANIFEST.json","gate_pins.json","run_gate.py"].sort();
 for(const p of modified)put("history/fence2_reviewed/"+p,baseFiles[p]);
 for(const p of ["prior/fence2_full_control_review/INDEPENDENT_CONTROL_REVIEW.json","prior/fence2_full_control_review/SOURCE_READBACK.json"])put(p,baseFiles[p]);
 for(const [id,t]of Object.entries(raw))put("history/fence2_reviewed_authority/"+id+".json",t);
 const pairs=[['claim["fence"] == 2','claim["fence"] == 3'],['pins["native_task_fence"] == 2','pins["native_task_fence"] == 3']];
 const replace=(s,changes,unique)=>{for(const [a,b]of changes){if(unique&&s.split(a).length!==2)throw Error("not unique "+a);s=s.replace(a,b);}return s;};
 for(const p of ["run_gate.py","PREFLIGHT_ADAPTER.py.txt"])put(p,replace(baseFiles[p],pairs,true));
 put("AUTHOR_DATA_CHECKER.js",replace(baseFiles["AUTHOR_DATA_CHECKER.js"],[["claim.fence===2","claim.fence===3"],["pins.native_task_fence===2","pins.native_task_fence===3"],...pairs],true));
 put("ACTUAL_NATIVE_CLAIM.json",J({task:cfg.claim}));
 for(const p of ["AUTHOR_BASELINE_BINDINGS.json","BUILD_INPUT_LOCATORS.json"]){const o=JSON.parse(baseFiles[p]);o.config.task_fence=3;o.claim={task:cfg.claim};put(p,J(o));}
 const cd=JSON.parse(baseFiles["CONTROLLER_DELTA.json"]);cd.after=H.pins(F["run_gate.py"]);cd.groups=cd.groups.map(g=>({...g,after:replace(g.after,pairs,false)}));put("CONTROLLER_DELTA.json",J(cd));
 const pd=JSON.parse(baseFiles["CONFIG_DELTA.json"]);pd.groups=pd.groups.map(g=>g.key==="native_task_fence"?{...g,after:3}:g);put("CONFIG_DELTA.json",J(pd));
 const ready=JSON.parse(baseFiles["READINESS.json"]);ready.claim=cfg.claim;put("READINESS.json",J(ready));
 put("FENCE3_AUTHOR_BUILDER.js",buildFence3Core.toString()+"\n");
 put("FENCE3_DATA_CHECKER.js",checkerText);
 put("FENCE3_DATA_INPUT_RECIPE.json","{}\n");put("FENCE3_DATA_CHECKS.json","{}\n");
 const actions={controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0};
 put("FENCE3_PREPARATION_HISTORY.json",J({schema:1,original_candidate:cfg.base,previous_genuine_review:cfg.review,previous_genuine_readback:cfg.parent,original_f2_claim:JSON.parse(baseFiles["ACTUAL_NATIVE_CLAIM.json"]),current_f3_claim:{task:cfg.claim},
  runtime_reset:{observed:true,external_mutations_before_reset:0,unsaved_first_attempt_lost:true,retained_observation_only:"The interrupted first preparation returned 14319 full DATA predicates passed and one bounded selector failure: actions.native was absent in the declared actions.Lean schema. Exact unsaved attempt source/report bodies were lost at runtime replacement; no reconstructed bodies are claimed.",current_selector:"actions.Lean"},
  verification_basis:"Reuse genuine full f2 approval and authenticated rows; verify the bounded amendment. Original 14207 author records remain exact and historical. No current full baseline checker rerun is claimed.",current_independent_approval:"PENDING",actions}));
 put("FENCE3_AUTHORITY_AMENDMENT.json",J({schema:1,status:"INACTIVE_AUTHORITY_ONLY_FENCE3",base:{commit:cfg.base,tree:cfg.base_tree,packet_tree:cfg.base_packet,root:cfg.root,files:2364},parent:cfg.parent,previous_genuine_review:{commit:cfg.review,root:cfg.review_root},previous_genuine_readback:{commit:cfg.parent,root:cfg.readback_root},claim:cfg.claim,
  modified_paths:modified,whole_inverse:modified.map(path=>({path,before:baseRows[path],preserved_before:"history/fence2_reviewed/"+path,after_identity:"Current whole-body map or external current gate_pins readback."})),executable_literal_delta:pairs.map(([before,after])=>({before,after,occurrences:1})),
  exact_inverse_rule:"Restore all seventeen preserved before bodies and remove additions. The packet must equal e4b44b64c0c1923f293f27ebd8eb4fa1c156de8d.",
  unchanged_scope:{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9},unchanged_source_audit_workflow_helpers_native_resources:true,previous_full_report_is_historical:true,
  unlaunched_prior_finalization:{commit:"add9f7cc7a463ca0c0e3c9ffd595368624d68dfb",tree:"13cfe80c0b351d61250a84104bf66d3322e6033a",parent:"afe76be9dfc4f4aaaf2b23110b4bff2f08260073",root_preservation:"ca0804bedc324ce498726ffe6a957d1a07cc4b26",branch_created:false,native_attempts:0,evidence_basis:"Actual raw Git commit retained; Root supplies no-dispatch and unused-route facts."},
  active_workflow_adopted:false,live_lease_verification:"Root alone before activation",native_acceptance:null,actions}));
 put("DATA_REPRODUCTION.md","# Fence 3 authority amendment\n\nUse FENCE3_DATA_INPUT_RECIPE.json and evaluate only AUTHOR_HASH_HELPERS.js plus FENCE3_DATA_CHECKER.js. Call verifyFence3Authority(files,H), H={pins,canon,treeFromFiles}; compare the complete result with FENCE3_DATA_CHECKS.json.\n\nThe genuine full f2 approval and readback are under prior/fence2_full_control_review. AUTHOR_DATA_CHECKS.json remains the exact historical 14207-record f2 report. The four authority selectors in AUTHOR_DATA_CHECKER.js and its full input recipe are updated for optional complete DATA reproduction; report is null because no current full-baseline rerun is claimed.\n\nAll seventeen overwritten bodies are under history/fence2_reviewed. Their inverse reconstructs the original2364-body packet. All source, audit, inputs, objects, workflow, helper, runtime and limits remain exact. Only two strict controller fence literals change. Root alone verifies live authority, finalizes and activates. No controller/helper/Python/Lean/model/original/ref execution occurs here.\n");
 return {files:F,rows:R,modified};
}

function finalizeFence3(core,baseFiles,baseRows,H,coreBuilderSource){
 const F=core.files,R=core.rows,J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>H.canon(a)===H.canon(b);
 const put=(p,s)=>{F[p]=s;R[p]={path:p,mode:"100644",...H.pins(s)};};
 put("FENCE3_AUTHOR_BUILDER.js",coreBuilderSource+"\n\n"+finalizeFence3.toString()+"\n");
 const N=Object.keys(R).length,claim=JSON.parse(F["ACTUAL_NATIVE_CLAIM.json"]).task;
 const req=JSON.parse(baseFiles["CONTROL_REVIEW_REQUIREMENTS.json"]);req.current_file_count=N;req.pin_count=N-1;req.immutable_approval_count=N-2;req.current_claim=claim;req.approved_code_sha256=Object.fromEntries(req.code_files.map(p=>[p,R[p].sha256]));put("CONTROL_REVIEW_REQUIREMENTS.json",J(req));
 const inv=JSON.parse(baseFiles["CHANGE_INVENTORY.json"]);inv.files=N;inv.actual_fence=3;inv.current_authority_amendment="FENCE3_AUTHORITY_AMENDMENT.json";put("CHANGE_INVENTORY.json",J(inv));
 const model=JSON.parse(baseFiles["PIN_EXPORT_DATA_MODEL.json"]);model.all_pin_rows_checked=N-1;model.present_pin_rows=N-5;put("PIN_EXPORT_DATA_MODEL.json",J(model));
 const added=Object.keys(R).filter(p=>!baseRows[p]).sort(),recipe=JSON.parse(baseFiles["AUTHOR_DATA_INPUT_RECIPE.json"]);
 recipe.current_files=["gate_pins.json",...Array.from(new Set([...recipe.current_files.filter(p=>p!=="gate_pins.json"),...added])).sort()];recipe.current_text_count=recipe.current_files.length;recipe.immutable_body_count=N;recipe.report=null;recipe.historical_report="AUTHOR_DATA_CHECKS.json";recipe.current_bounded_recipe="FENCE3_DATA_INPUT_RECIPE.json";recipe.current_full_report_not_claimed=true;put("AUTHOR_DATA_INPUT_RECIPE.json",J(recipe));
 const bounded=Object.keys(F).sort();put("FENCE3_DATA_INPUT_RECIPE.json",J({schema:1,entrypoint:"verifyFence3Authority(files,H)",helper:"AUTHOR_HASH_HELPERS.js",checker:"FENCE3_DATA_CHECKER.js",report:"FENCE3_DATA_CHECKS.json",H:["pins","canon","treeFromFiles"],current_files:bounded,current_text_count:bounded.length,prior_full_report_preserved:true,full_baseline_checker_rerun:false,data_only:true}));
 function regenerate(){
  const excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"],rows=Object.values(R).filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path));
  const t=J({schema:1,status:"FROZEN_CURRENT_INACTIVE_GATE_BODY_BINDINGS",excluded,rows});put("SOURCE_MANIFEST.json",t);put("BODY_BINDINGS.json",t);
  const p=JSON.parse(baseFiles["gate_pins.json"]);p.native_task_fence=3;p.files=Object.fromEntries(Object.keys(R).filter(p=>p!=="gate_pins.json").sort().map(p=>[p,R[p].sha256]));put("gate_pins.json",J(p));
 }
 const verify=new Function(F["FENCE3_DATA_CHECKER.js"]+";return verifyFence3Authority;")();
 regenerate();const first=verify(F,H);if(first.failed.length)return {files:F,rows:R,report:first,stable:false,phase:"first"};
 put("FENCE3_DATA_CHECKS.json",J(first));regenerate();const second=verify(F,H);
 const actualModified=Object.keys(baseRows).filter(p=>!eq(baseRows[p],R[p])).sort();
 return {files:F,rows:R,report:second,stable:eq(first,second)&&second.failed.length===0&&eq(actualModified,core.modified),modified:core.modified,added,counts:{files:N,pins:N-1,immutable:N-2,code:5},packet_tree:H.treeFromFiles(Object.values(R)).sha};
}
