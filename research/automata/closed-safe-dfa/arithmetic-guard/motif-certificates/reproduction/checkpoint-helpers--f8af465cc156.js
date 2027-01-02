
const P196Repo="taco-jpg/p196-algorithm";
async function checkpointJSON(path){
 const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+P196Repo+"/"+path});
 if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("Read failed "+path);
 return JSON.parse(r.structuredContent.content);
}
async function publishCheckpoint(key,message,maxAttempts=5){
 const entries=load(key+"_entries");
 if(!Array.isArray(entries)||entries.length===0)throw Error("Missing checkpoint entries");
 if(new Set(entries.map(x=>x.path)).size!==entries.length)throw Error("Duplicate checkpoint path");
 for(let attempt=1;attempt<=maxAttempts;attempt++){
   const head=await checkpointJSON("git/ref/heads/main"),parent=head.object.sha;
   const prior=await checkpointJSON("git/commits/"+parent);
   const treeReply=await tools.mcp__codex_apps__github_create_tree({repository_full_name:P196Repo,base_tree_sha:prior.tree.sha,tree_elements:entries});
   const tree=treeReply.structuredContent?.sha;if(treeReply.isError||!tree)throw Error("Create tree failed");
   const commitReply=await tools.mcp__codex_apps__github_create_commit({repository_full_name:P196Repo,parent_sha:parent,tree_sha:tree,message});
   const commit=commitReply.structuredContent?.sha;if(commitReply.isError||!commit)throw Error("Create commit failed");
   const proposed={commit,tree,parent,paths:entries.length,attempt};store(key+"_proposed",proposed);
   const update=await tools.mcp__codex_apps__github_update_ref({repository_full_name:P196Repo,branch_name:"main",sha:commit,expected_sha:parent,force:false});
   if(!update.isError&&update.structuredContent?.success){store(key+"_publish_result",proposed);return proposed;}
   const next=await checkpointJSON("git/ref/heads/main");if(next.object.sha===commit){store(key+"_publish_result",proposed);return proposed;}
   store(key+"_lease_retry_"+attempt,{proposed,next:next.object.sha});
   if(next.object.sha===parent)throw Error("Ref update failed without concurrent advance");
 }
 throw Error("Concurrent main advances exhausted bounded CAS attempts");
}
async function verifyCheckpointPaths(commit,tree,parent,entries){
 const actual=await checkpointJSON("git/commits/"+commit);
 if(actual.tree.sha!==tree||actual.parents.length!==1||actual.parents[0].sha!==parent)throw Error("Checkpoint commit identity");
 const cache=new Map();
 async function readTree(sha){if(!cache.has(sha))cache.set(sha,checkpointJSON("git/trees/"+sha));return cache.get(sha);}
 const checks=[];
 for(const e of entries){
   const parts=e.path.split("/");let sha=tree,found=null;
   for(let i=0;i<parts.length;i++){
     const t=await readTree(sha);if(t.truncated)throw Error("Truncated tree");
     found=t.tree.find(x=>x.path===parts[i]);if(!found)break;sha=found.sha;
     if(i<parts.length-1&&found.type!=="tree"){found=null;break;}
   }
   checks.push({path:e.path,sha:e.sha,matched:!!found&&found.type===e.type&&found.mode===e.mode&&found.sha===e.sha});
 }
 return{schema:"P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1",status:checks.every(x=>x.matched)?"ALL_PATHS_MATCH":"MISMATCH",commit,tree,parent,paths:entries.length,tree_reads:cache.size,mismatches:checks.filter(x=>!x.matched).length,checks};
}
