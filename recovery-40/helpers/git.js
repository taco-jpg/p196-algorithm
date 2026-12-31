return function(H,T,tools,store,load){
 async function get(kind,sha){
  if(!["commit","tree"].includes(kind)||!/^[0-9a-f]{40}$/.test(sha))throw Error("GIT_OBJECT_SELECTOR");
  const cached=load("recovered:git:"+kind+":"+sha);if(cached)return cached;
  const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/"+kind+"s/"+sha});
  if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("GIT_OBJECT_PROVIDER");
  const raw=r.structuredContent.content,p=JSON.parse(raw);
  if(p.sha!==sha)throw Error("GIT_OBJECT_SHA");
  if(kind==="tree"&&(p.truncated!==false||!Array.isArray(p.tree)||T(H,p.tree).sha!==sha))throw Error("COMPLETE_RAW_TREE_IDENTITY");
  if(kind==="commit"&&(!/^[0-9a-f]{40}$/.test(p.tree?.sha)||!Array.isArray(p.parents)||p.parents.some(x=>!/^[0-9a-f]{40}$/.test(x.sha))))throw Error("COMMIT_TREE_PARENT_DOMAIN");
  const v={identity:H.pin(raw),complete_provider_utf8:raw,parsed:p};
  if(v.identity.bytes<=131072)store("recovered:git:"+kind+":"+sha,v);return v;
 }
 return{get,treeHash:entries=>T(H,entries).sha};
};