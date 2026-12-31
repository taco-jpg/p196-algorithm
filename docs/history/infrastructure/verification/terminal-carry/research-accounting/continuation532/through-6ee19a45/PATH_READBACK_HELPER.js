async function verifyCheckpointPaths(commitSha,treeSha,parent,entries){
 const base="https://api.github.com/repos/taco-jpg/p196-algorithm",cache=new Map();
 async function get(path){const r=await tools.mcp__codex_apps__github_fetch({url:base+path});if(r.isError)throw Error("Fetch failed "+path);return JSON.parse(r.structuredContent.content);}
 function tree(sha){if(!cache.has(sha))cache.set(sha,get("/git/trees/"+sha).then(t=>{if(t.truncated||t.sha!==sha)throw Error("Tree identity/truncation "+sha);return t;}));return cache.get(sha);}
 const c=await get("/git/commits/"+commitSha);if(c.sha!==commitSha||c.tree.sha!==treeSha||c.parents.length!==1||c.parents[0].sha!==parent)throw Error("Commit binding");
 await tree(treeSha);
 const results=await Promise.allSettled(entries.map(async e=>{
  const parts=e.path.split("/");let sha=treeSha;
  for(let i=0;i<parts.length;i++){const t=await tree(sha),v=t.tree.find(x=>x.path===parts[i]);if(!v)throw Error("Missing "+e.path);if(i===parts.length-1){if(v.sha!==e.sha||v.type!==e.type||v.mode!==e.mode)throw Error("Leaf mismatch "+e.path);}else{if(v.type!=="tree")throw Error("Non-tree "+e.path);sha=v.sha;}}
  return e.path;
 }));
 for(const r of results)if(r.status!=="fulfilled")throw r.reason;
 return {schema:"P196_CP531_PHYSICAL_READBACK_V1",commit:commitSha,tree:treeSha,parent,paths:entries.length,trees_read:cache.size,all_matched:true,source_invocations:0};
}
