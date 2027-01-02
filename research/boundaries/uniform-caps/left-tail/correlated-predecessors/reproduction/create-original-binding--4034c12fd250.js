async function createOriginalReviewedBinding(label,index,binding){
const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
if(load(label+"_creation"+index))throw Error("Original create already completed");
if(load(label+"_creation_attempt"+index))throw Error("Original create already attempted; inspect custody without replay");
const get=async p=>{const r=await tools.mcp__codex_apps__github_fetch({url:base+p});if(r.isError)throw Error("Binding read "+p);return{response:r,data:JSON.parse(r.structuredContent.content)};};
const ref=await get("/git/ref/heads/main"),c=await get("/git/commits/"+ref.data.object.sha);
let tree=c.data.tree.sha,absent=false;
for(const [i,part]of binding.path.split("/").entries()){const t=await get("/git/trees/"+tree);if(t.data.truncated)throw Error("Truncated binding tree");const e=t.data.tree.find(x=>x.path===part);if(!e){absent=true;break;}if(i===binding.path.split("/").length-1)throw Error("Binding exists; no create replay");if(e.type!=="tree")throw Error("Binding ancestor");tree=e.sha;}
if(!absent)throw Error("No complete absence");
const args={repository_full_name:repo,branch:"main",path:binding.path,message:"P196 Root361: bind exact original "+label+" target "+index+" to its actual run",content:binding.content_utf8};
store(label+"_creation_attempt"+index,{arguments:args,absence_head:ref.data.object.sha});
const response=await tools.mcp__codex_apps__github_create_file(args);store(label+"_creation_response"+index,response);
if(response.isError||Object.keys(response.structuredContent||{}).join(",")!=="commit_sha"||!/^[0-9a-f]{40}$/.test(response.structuredContent.commit_sha))throw Error("No supported original creation success; never repeat");
const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
await save(label+"_original_create_capture"+index,{tool:"mcp__codex_apps__github_create_file",arguments:args,original_response:response,source_git_blob:binding.binding.source.git_blob,absence_head:ref.data.object.sha});
const full=await get("/commits/"+response.structuredContent.commit_sha),f=full.data.files;
if(full.data.parents.length!==1||f.length!==1||f[0].filename!==binding.path||f[0].status!=="added"||f[0].sha!==binding.content_identity.git_blob)throw Error("Creation was not exact sole-added file");
const rb=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:binding.path,ref:response.structuredContent.commit_sha,encoding:"utf-8"});
if(rb.isError||rb.structuredContent.content!==binding.content_utf8||rb.structuredContent.sha!==binding.content_identity.git_blob)throw Error("Full binding readback mismatch");
const record={tool:"mcp__codex_apps__github_create_file",arguments:args,original_response:response,source_git_blob:binding.binding.source.git_blob,full_creation_commit:full.data,full_commit_response:full.response,full_file_readback:rb,absence_head:ref.data.object.sha,binding:binding.binding,binding_identity:binding.content_identity};
store(label+"_creation"+index,record);
const custody=await save(label+"_creation_custody"+index,record);return {source:record.source_git_blob,commit:response.structuredContent.commit_sha,binding:binding.content_identity,custody:custody.identity};
}