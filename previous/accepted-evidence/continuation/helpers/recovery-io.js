
return function(H,tools,store,load){
const repo="taco-jpg/p196-algorithm";
function unwrap(r){if(r.isError)throw new Error(JSON.stringify(r.content));const s=r.structuredContent;if(!s||typeof s.content!=="string")throw new Error("no whole content");return s.content;}
async function read(sha){const key="recovery:blob:"+sha;const old=load(key);if(old)return old;const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:sha});const body=unwrap(r),identity=H.pin(body);if(identity.git_blob!==sha)throw new Error("whole blob mismatch "+sha);const v={body,identity};store(key,v);return v;}
async function host(body,label){const identity=H.pin(body);const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:body,encoding:"utf-8"});store("recovery:create:"+label,r);if(r.isError||r.structuredContent?.sha!==identity.git_blob)throw new Error("create blob mismatch "+label);const v=await read(identity.git_blob);store("artifact:"+label,v);return v;}
return {read,host};
};