
return function(H,T,tools,store,load){
const repo="taco-jpg/p196-algorithm";
async function get(kind,sha){const key="recovery:git:"+kind+":"+sha,old=load(key);if(old)return old;if(!["tree","commit"].includes(kind))throw new Error("kind");const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/"+kind+"s/"+sha});if(r.isError)throw new Error(JSON.stringify(r.content));const body=r.structuredContent?.content;if(typeof body!=="string")throw new Error("no provider body");const parsed=JSON.parse(body);if(parsed.sha!==sha)throw new Error("provider SHA");if(kind==="tree"){if(parsed.truncated||T(H,parsed.tree).sha!==sha)throw new Error("raw tree mismatch");}const v={identity:H.pin(body),complete_provider_utf8:body,parsed};store(key,v);return v;}
return {get,treeHash:entries=>T(H,entries).sha};
};