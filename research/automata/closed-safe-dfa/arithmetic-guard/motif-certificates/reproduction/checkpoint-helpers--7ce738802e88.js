
async function checkpointJson(url) {
  const r=await tools.mcp__codex_apps__github_fetch({url});
  if(r.isError)throw new Error(JSON.stringify(r));
  const c=r.structuredContent?.content;
  if(typeof c!=="string")throw new Error("GitHub JSON response missing content");
  return JSON.parse(c);
}
async function publishCheckpoint(key,message,maxAttempts=5) {
  const entries=load(key+"_entries"), repo="taco-jpg/p196-algorithm";
  if(!Array.isArray(entries)||entries.length===0)throw new Error("No checkpoint entries");
  for(let attempt=1;attempt<=maxAttempts;attempt++){
    const ref=await checkpointJson("https://api.github.com/repos/"+repo+"/git/ref/heads/main");
    const parent=ref.object.sha;
    const head=await checkpointJson("https://api.github.com/repos/"+repo+"/git/commits/"+parent);
    const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:head.tree.sha,tree_elements:entries});
    if(tr.isError||!tr.structuredContent?.sha)throw new Error("Tree creation failed "+JSON.stringify(tr));
    const tree=tr.structuredContent.sha;
    const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,message,parent_sha:parent,tree_sha:tree});
    if(cr.isError||!cr.structuredContent?.sha)throw new Error("Commit creation failed "+JSON.stringify(cr));
    const commit=cr.structuredContent.sha, result={commit,tree,parent,paths:entries.length,attempt};
    store(key+"_publication_attempt_"+attempt,result);
    const ur=await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",sha:commit,expected_sha:parent,force:false});
    store(key+"_ref_result_"+attempt,ur);
    if(!ur.isError&&ur.structuredContent?.success){store(key+"_publish_result",result);return result;}
    const latest=await checkpointJson("https://api.github.com/repos/"+repo+"/git/ref/heads/main");
    if(latest.object.sha===commit){store(key+"_publish_result",result);return result;}
    if(latest.object.sha===parent)throw new Error("Publication rejected without concurrent head change "+JSON.stringify(ur));
  }
  throw new Error("CAS retry budget exhausted");
}
async function verifyCheckpointPaths(commit,tree,parent,entries) {
  const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
  const c=await checkpointJson(base+"/git/commits/"+commit);
  if(c.tree.sha!==tree||!c.parents.some(x=>x.sha===parent))throw new Error("Checkpoint commit identity mismatch");
  const cache=new Map();
  function getTree(sha){if(!cache.has(sha))cache.set(sha,checkpointJson(base+"/git/trees/"+sha));return cache.get(sha);}
  const checks=await Promise.all(entries.map(async e=>{
    const parts=e.path.split("/");let cursor=tree,found=null;
    for(let i=0;i<parts.length;i++){
      const t=await getTree(cursor);found=t.tree.find(x=>x.path===parts[i]);
      if(!found)return{path:e.path,sha:e.sha,matched:false,reason:"missing"};
      if(i<parts.length-1){if(found.type!=="tree")return{path:e.path,sha:e.sha,matched:false,reason:"not-directory"};cursor=found.sha;}
    }
    return{path:e.path,sha:e.sha,matched:found.sha===e.sha&&found.type===e.type&&found.mode===e.mode};
  }));
  const mismatches=checks.filter(x=>!x.matched).length;
  return{schema:"P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1",status:mismatches?"PATH_MISMATCH":"ALL_PATHS_MATCH",commit,tree,parent,paths:entries.length,tree_reads:cache.size,mismatches,checks};
}
