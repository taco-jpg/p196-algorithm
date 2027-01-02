async function activateReviewedTransportShortLease(label,entries,activationPath,activationTemplate,manifest,absentPaths,exactPaths){
const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo,cache=load("publication_tree_cache")||{};
const get=async p=>{const r=await tools.mcp__codex_apps__github_fetch({url:base+p});if(r.isError)throw Error("Static read "+p);return{response:r,data:JSON.parse(r.structuredContent.content)};};
async function tree(s){if(!cache[s]){const r=await get("/git/trees/"+s);if(r.data.truncated)throw Error("Truncated static tree");cache[s]=r.data;store("publication_tree_cache",cache);}return cache[s].tree;}
async function lookup(root,path){let s=root;const p=path.split("/");for(let i=0;i<p.length;i++){const e=(await tree(s)).find(x=>x.path===p[i]);if(!e)return null;if(i===p.length-1)return e;if(e.type!=="tree")throw Error("Static ancestor");s=e.sha;}}
if(load(label+"_activation_publication"))throw Error("Already activated");
const ref=await get("/git/ref/heads/main"),head=ref.data.object.sha,c=await get("/git/commits/"+head);
for(const e of entries.concat(exactPaths||[])){const a=await lookup(c.data.tree.sha,e.path);if(!a||a.sha!==e.sha||a.mode!==e.mode||a.type!==e.type)throw Error("Static mismatch "+e.path);}
for(const path of [activationPath,...absentPaths])if(await lookup(c.data.tree.sha,path))throw Error("Current path already exists "+path);
store(label+"_verified_static_parent",{head,tree:c.data.tree.sha,entries,absentPaths,exactPaths,ref:ref.response,commit:c.response});
const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
const record={...activationTemplate,manifest:manifest.identity,static_parent:head};
const saved=await save(label+"_activation_record",record);
const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.data.tree.sha,tree_elements:[{path:activationPath,mode:"100644",type:"blob",sha:saved.identity.git_blob}]});
store(label+"_activation_tree_response",tr);if(tr.isError||!tr.structuredContent?.sha)throw Error("Activation tree failed");
const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:head,tree_sha:tr.structuredContent.sha,message:"P196: activate reviewed "+label+" original object transport"});
store(label+"_activation_commit_response",cr);if(cr.isError||!cr.structuredContent?.sha)throw Error("Activation commit failed");
const args={repository_full_name:repo,branch_name:"main",sha:cr.structuredContent.sha,expected_sha:head,force:false};store(label+"_activation_ref_attempt",args);
const ur=await tools.mcp__codex_apps__github_update_ref(args);store(label+"_activation_ref_response",ur);if(ur.isError||ur.structuredContent?.success!==true)throw Error("Activation CAS rejected; inspect current ref and path");
const full=await get("/commits/"+cr.structuredContent.sha),f=full.data.files;
if(full.data.sha!==cr.structuredContent.sha||full.data.parents.length!==1||full.data.parents[0].sha!==head||full.data.commit.tree.sha!==tr.structuredContent.sha||f.length!==1||f[0].filename!==activationPath||f[0].status!=="added"||f[0].sha!==saved.identity.git_blob)throw Error("Sole activation full commit mismatch");
const out={head:cr.structuredContent.sha,parent:head,tree:tr.structuredContent.sha,entries:[{path:activationPath,mode:"100644",type:"blob",sha:saved.identity.git_blob}],reference_arguments:args,original_ref_success:ur,full_commit:full.response};
store(label+"_activation_publication",out);return out;
}