async function activateOriginal37ArchiveRecovery(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H();
 if(!load("g37_archive_recovery_peer_pin")||!load("g37_archive_recovery_release_pin")||load("g37_archive_recovery_stage_verification")?.status!=="ALL_PATHS_MATCH"||load("g37_archive_activation_successful"))throw Error("recovery activation precondition");
 const repo="taco-jpg/p196-algorithm",root="research/checkpoints/494839-original-guard37/archive-recovery";
 const rr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/ref/heads/main"});
 if(rr.isError)throw Error(JSON.stringify(rr));const head=JSON.parse(rr.structuredContent.content).object.sha;
 if(head===load("g37_archive_activation_candidate_commit")){store("g37_archive_activation_successful",true);store("g37_archive_activation_commit",head);return{status:"prior_publication_confirmed",commit:head};}
 const cr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+head});
 if(cr.isError)throw Error(JSON.stringify(cr));const base=JSON.parse(cr.structuredContent.content);store("g37_archive_activation_parent",base);
 const expected=[["program",root+"/PROGRAM.py",load("g37_archive_recovery_program_pin")],["manifest",root+"/MANIFEST.json",load("g37_archive_recovery_manifest_pin")],["workflow",".github/workflows/research-494839-original37-archive-recovery-once.yml",load("g37_archive_recovery_workflow_pin")]];
 const reads=await Promise.allSettled([...expected.map(async([name,path,pin])=>{const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/contents/"+path+"?ref="+head});if(r.isError)throw Error(JSON.stringify(r));const got=H.textPin(r.structuredContent.content);if(!H.equal(got,pin))throw Error("recovery parent mismatch "+name);return{name,path,pin:got};}),(async()=>{const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/contents/"+root+"?ref="+head});if(r.isError)throw Error(JSON.stringify(r));const d=JSON.parse(r.structuredContent.content);if(!Array.isArray(d)||d.some(x=>x.name==="ACTIVATE.json"))throw Error("recovery activation exists or directory mismatch");return{activation_absent:true};})()]);
 const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});store("g37_archive_activation_parent_checks",checks);
 const act={schema:"P196_ORIGINAL37_ARCHIVE_RECOVERY_ACTIVATION_V1",status:"ROOT_ACTIVATED_EVIDENCE_ONLY",program:load("g37_archive_recovery_program_pin"),manifest:load("g37_archive_recovery_manifest_pin"),workflow:load("g37_archive_recovery_workflow_pin"),stage_commit:head,original_run_id:53109759010,artifact_id:18389517534,automatic_retry_allowed:false,native_reexecution_authorized:false};
 const ap=await IO.put("g37_archive_activation",act);store("g37_archive_activation",act);
 const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}];
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:base.tree.sha,tree_elements:entries});if(tr.isError)throw Error(JSON.stringify(tr));store("g37_archive_activation_tree",tr.structuredContent.sha);
 const cm=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:head,tree_sha:tr.structuredContent.sha,message:"research(p196): recover original37 artifact bytes once without native replay"});if(cm.isError)throw Error(JSON.stringify(cm));store("g37_archive_activation_candidate_commit",cm.structuredContent.sha);
 const up=await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:head,sha:cm.structuredContent.sha,force:false});store("g37_archive_activation_ref_result",up);
 if(up.structuredContent?.success){store("g37_archive_activation_successful",true);store("g37_archive_activation_commit",cm.structuredContent.sha);}
 return{parent:head,commit:cm.structuredContent.sha,activation:ap,checks:checks.length,ref:up.structuredContent||up};
}
