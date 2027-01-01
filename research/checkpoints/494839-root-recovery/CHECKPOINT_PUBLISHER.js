async function publishCheckpoint(key,message,limit=5){
const repo="taco-jpg/p196-algorithm", entries=load(key+"_entries");
if(!Array.isArray(entries)||!entries.length)throw Error("Missing entries");
if(new Set(entries.map(x=>x.path)).size!==entries.length)throw Error("Duplicate paths");
async function api(path){const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/"+path});if(r.isError)throw Error("GET "+path);return JSON.parse(r.structuredContent.content);}
for(let i=0;i<limit;i++){
 const ref=await api("git/ref/heads/main"),base=ref.object.sha,commit=await api("git/commits/"+base);
 store(key+"_base",base);
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:commit.tree.sha,tree_elements:entries});
 if(tr.isError||!tr.structuredContent?.sha)throw Error("Create tree failed");
 const tree=tr.structuredContent.sha;store(key+"_tree",tree);
 const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:base,tree_sha:tree,message});
 if(cr.isError||!cr.structuredContent?.sha)throw Error("Create commit failed");
 const candidate=cr.structuredContent.sha;store(key+"_candidate_commit",candidate);
 const rr=await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:base,sha:candidate,force:false});
 store(key+"_ref_result",rr);
 if(!rr.isError&&rr.structuredContent?.success){store(key+"_commit",candidate);return{commit:candidate,tree,parent:base,paths:entries.length,attempt:i+1};}
 const latest=await api("git/ref/heads/main");
 if(latest.object.sha===candidate){store(key+"_commit",candidate);return{commit:candidate,tree,parent:base,paths:entries.length,attempt:i+1,recovered_after_response:true};}
 const conflicts=load(key+"_conflicts")||[];conflicts.push({base,candidate,latest:latest.object.sha,response:rr});store(key+"_conflicts",conflicts);
 if(latest.object.sha===base)throw Error("Ref not advanced; inspect rejection");
}throw Error("CAS conflict limit reached without forced update");
}