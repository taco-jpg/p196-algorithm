return function(H,T,tools,store,load){
 const repo="taco-jpg/p196-algorithm";
 function treeHash(entries){return T(H,entries).sha;}
 async function get(kind,sha){
  if(!["tree","commit"].includes(kind)||!/^[0-9a-f]{40}$/.test(sha))throw Error("EXACT_GIT_OBJECT_REQUEST");
  const key="recovered:git:"+kind+":"+sha,prior=load(key);if(prior)return prior;
  const reply=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/"+(kind==="tree"?"trees":"commits")+"/"+sha});
  if(reply.isError||typeof reply.structuredContent?.content!=="string")throw Error("WHOLE_GIT_PROVIDER:"+kind+":"+sha);
  const raw=reply.structuredContent.content,p=JSON.parse(raw);if(p.sha!==sha)throw Error("GIT_IDENTITY");
  if(kind==="tree"){
   if(p.truncated!==false||!Array.isArray(p.tree))throw Error("COMPLETE_RAW_TREE");
   const modes={"040000":"tree","100644":"blob","100755":"blob","120000":"blob","160000":"commit"};
   for(const e of p.tree)if(!e.path||e.path.includes("\0")||e.path==="."||e.path===".."||modes[e.mode]!==e.type)throw Error("TYPED_TREE_ENTRY");
   if(treeHash(p.tree)!==sha)throw Error("RAW_TREE_HASH");
  }else if(!p.tree||!/^[0-9a-f]{40}$/.test(p.tree.sha)||!Array.isArray(p.parents)||p.parents.some(x=>!/^[0-9a-f]{40}$/.test(x.sha)))throw Error("COMPLETE_COMMIT_METADATA");
  const value={identity:H.pin(raw),complete_provider_utf8:raw,parsed:p};store(key,value);return value;
 }
 return {get,treeHash};
};