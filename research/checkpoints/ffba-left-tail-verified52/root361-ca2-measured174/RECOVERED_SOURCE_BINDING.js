async function createOriginalReviewedBinding(label,index,file){
const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
if(load(label+"_creation_attempt"+index))throw Error("Original creation already attempted; inspect saved response");
const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
const expected={...H.fileIdentity(file.content_utf8),git_blob:H.gitBlobSha(file.content_utf8)};
if(JSON.stringify(expected)!==JSON.stringify(file.content_identity))throw Error("Rendered content identity differs");
const before=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:file.path,ref:"main",encoding:"utf-8"});
if(!before.isError||before.structuredContent?.error_code!=="NOT_FOUND")throw Error("Create-only path absence not established");
const args={repository_full_name:repo,branch:"main",path:file.path,message:"P196: reserve original reviewed source "+file.binding.source.git_blob,content:file.content_utf8};
await save(label+"_creation_attempt"+index,{tool:"mcp__codex_apps__github_create_file",arguments:args,source_git_blob:file.binding.source.git_blob,maximum_calls:1});
const response=await tools.mcp__codex_apps__github_create_file(args);
store(label+"_creation_response"+index,response);
await save(label+"_creation_response_capture"+index,{arguments:args,original_response:response});
if(response.isError||!response.structuredContent?.commit_sha)throw Error("Original create did not return supported success; do not repeat");
const sha=response.structuredContent.commit_sha;
const cr=await tools.mcp__codex_apps__github_fetch({url:base+"/commits/"+sha});
if(cr.isError)throw Error("Creation commit unavailable");
const commit=JSON.parse(cr.structuredContent.content);
if(commit.sha!==sha||commit.parents.length!==1||commit.files.length!==1||commit.files[0].status!=="added"||commit.files[0].filename!==file.path||commit.files[0].sha!==expected.git_blob)throw Error("Original creation not sole expected addition");
const fr=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:file.path,ref:sha,encoding:"utf-8"});
if(fr.isError||fr.structuredContent.content!==file.content_utf8||fr.structuredContent.sha!==expected.git_blob)throw Error("Exact original file readback differs");
const result={tool:"mcp__codex_apps__github_create_file",source_git_blob:file.binding.source.git_blob,arguments:args,original_response:response,full_creation_commit:commit};
store(label+"_creation"+index,result);
await save(label+"_creation_custody"+index,{...result,full_creation_commit_response:cr,full_original_file_response:fr,content_identity:expected});
return result;
}