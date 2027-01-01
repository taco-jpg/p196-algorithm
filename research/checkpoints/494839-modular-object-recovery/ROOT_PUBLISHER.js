async function activateModularByteRecovery(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H();
 if(load("modular_recovery_activated"))throw Error("Already activated; use stored commit");
 const peer=load("modular_recovery_peer");
 if(!peer||!load("modular_recovery_peer_pin")||load("cp651_stage_verification")?.status!=="ALL_PATHS_MATCH")throw Error("Reviewed stage missing");
 const root="research/checkpoints/494839-modular-object-recovery",repo="taco-jpg/p196-algorithm";
 for(let attempt=1;attempt<=5;attempt++){
  const hr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/ref/heads/main"});if(hr.isError)throw Error("Head read");const head=JSON.parse(hr.structuredContent.content).object.sha;
  const cr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+head});if(cr.isError)throw Error("Commit read");const c=JSON.parse(cr.structuredContent.content);
  const files=[[root+"/CONTROLLER.py",load("modular_recovery_controller_pin")],[root+"/MANIFEST.json",load("modular_recovery_manifest_pin")],[".github/workflows/research-494839-modular-object-bytes-once.yml",load("modular_recovery_workflow_pin")]];
  const rr=await Promise.allSettled(files.map(async([path,pin])=>{const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/contents/"+path+"?ref="+head});if(r.isError||!H.equal(H.textPin(r.structuredContent.content),pin))throw Error("Prepared bytes changed "+path);return{path,pin};}));
  const checked=rr.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});
  const dr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/contents/"+root+"?ref="+head});if(dr.isError||JSON.parse(dr.structuredContent.content).some(x=>x.name==="ACTIVATE.json"))throw Error("Activation already exists");
  const activation={schema:"P196_MODULAR_BYTE_RECOVERY_ACTIVATION_V1",status:"ROOT_AUTHORIZED_EXACT_ARCHIVED_BYTE_RECOVERY",stage_commit:head,controller:load("modular_recovery_controller_pin"),manifest:load("modular_recovery_manifest_pin"),workflow:load("modular_recovery_workflow_pin"),peer:load("modular_recovery_peer_pin"),prepared_files:checked,lean_invocations_authorized:0,ref_updates_from_runner_authorized:0,automatic_retry_allowed:false};
  store("modular_recovery_activation",activation);const pin=await IO.put("modular_recovery_activation",activation);
  const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.tree.sha,tree_elements:[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:pin.git_blob}]});if(tr.isError)throw Error("Activation tree");
  const cm=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:head,tree_sha:tr.structuredContent.sha,message:"research(p196): recover three exact archived Lean objects without proof reexecution"});if(cm.isError)throw Error("Activation commit");
  store("modular_recovery_activation_candidate",cm.structuredContent.sha);
  const up=await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:head,sha:cm.structuredContent.sha,force:false});store("modular_recovery_activation_ref_result",up);
  if(up.structuredContent?.success){const out={commit:cm.structuredContent.sha,parent:head,tree:tr.structuredContent.sha,activation:pin,attempt};store("modular_recovery_activated",out);return out;}
 }
 throw Error("Five current-head conflicts; no forced ref");
}