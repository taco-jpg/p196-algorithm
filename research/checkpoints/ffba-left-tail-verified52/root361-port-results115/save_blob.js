async function save(key, data) {
 const raw = typeof data === "string" ? data : JSON.stringify(data,null,2)+"\n";
 const identity={...H.fileIdentity(raw),git_blob:H.gitBlobSha(raw)};
 const request={repository_full_name:repo,content:raw,encoding:"utf-8"};
 store(key+"_create_request",{identity,request});
 const response=await tools.mcp__codex_apps__github_create_blob(request);
 store(key+"_create_response",response);
 if(response.isError||response.structuredContent?.sha!==identity.git_blob) throw Error("Blob create failed "+key);
 const read=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:identity.git_blob});
 if(read.isError||read.structuredContent?.content!==raw) throw Error("Full blob readback differs "+key);
 const out={raw,identity,readback_verified:true};if(typeof data!=="string")out.data=data;
 store(key,out);return out;
}