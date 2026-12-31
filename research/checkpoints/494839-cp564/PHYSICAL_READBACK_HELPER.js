async function verifyCheckpointPaths(commit,tree,parent,entries){
 const repo="taco-jpg/p196-algorithm";
 async function fetchJSON(path){const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+path});if(r.isError)throw Error("Read "+path);return JSON.parse(r.structuredContent.content);}
 const c=await fetchJSON("/git/commits/"+commit);
 if(c.sha!==commit||c.tree.sha!==tree||c.parents.length!==1||c.parents[0].sha!==parent)throw Error("Commit binding");
 const cache=new Map();let count=0;
 async function getTree(sha){if(!cache.has(sha)){cache.set(sha,fetchJSON("/git/trees/"+sha));count++;}return cache.get(sha);}
 const root=await getTree(tree);
 await Promise.all(entries.map(async e=>{let node=root;const parts=e.path.split("/");for(let i=0;i<parts.length;i++){const x=node.tree.find(x=>x.path===parts[i]);if(!x)throw Error("Missing "+e.path);if(i===parts.length-1){if(x.type!=="blob"||x.sha!==e.sha||x.mode!==e.mode)throw Error("Mismatch "+e.path);}else{if(x.type!=="tree")throw Error("Not directory "+e.path);node=await getTree(x.sha);}}}));
 return{schema:"P196_PHYSICAL_CHECKPOINT_READBACK_V2",commit,tree,parent,paths:entries.length,trees_read:count,all_matched:true,source_invocations:0};
}