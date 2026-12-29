return async function(tools,store,H,kind,sha){
 const url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/"+(kind==="commit"?"commits/":"trees/")+sha;
 const result=await tools.mcp__codex_apps__github_fetch({url});const key="Main35Actual:"+kind+":"+sha;store(key+":provider",result);
 if(result.isError)throw Error("Provider failed "+kind+" "+sha);
 const raw=result.structuredContent?.content;if(typeof raw!=="string")throw Error("No complete provider content "+kind+" "+sha);
 const doc=JSON.parse(raw);if(doc.sha!==sha||doc.truncated===true)throw Error("Selector/truncation mismatch "+kind+" "+sha);
 const r={kind,sha,raw,provider_identity:H.pin(raw),doc};store(key,r);return{kind,sha,provider_identity:r.provider_identity,entries:doc.tree?.length};
};