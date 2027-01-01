async function verifyCheckpointPaths(commit,tree,parent,entries){
const repo="taco-jpg/p196-algorithm";
async function api(path){const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/"+path});if(r.isError)throw Error("GET "+path);return JSON.parse(r.structuredContent.content);}
const c=await api("git/commits/"+commit);
if(c.tree.sha!==tree||c.parents.length!==1||c.parents[0].sha!==parent)throw Error("Commit identity");
const cache=new Map();
async function getTree(sha){if(!cache.has(sha))cache.set(sha,api("git/trees/"+sha).then(x=>{if(x.truncated||x.sha!==sha)throw Error("Tree identity");return x.tree;}));return cache.get(sha);}
const checks=await Promise.all(entries.map(async e=>{
let sha=tree;const parts=e.path.split("/");
for(let i=0;i<parts.length;i++){const rows=await getTree(sha),v=rows.find(x=>x.path===parts[i]);if(!v)throw Error("Missing "+e.path);
 if(i===parts.length-1){if(v.sha!==e.sha||v.mode!==e.mode||v.type!==e.type)throw Error("Mismatch "+e.path);return{path:e.path,sha:v.sha,matched:true};}
 if(v.type!=="tree")throw Error("Not directory "+e.path);sha=v.sha;}
}));
return{schema:"P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1",status:"ALL_PATHS_MATCH",commit,tree,parent,paths:entries.length,tree_reads:cache.size,mismatches:0,checks};
}