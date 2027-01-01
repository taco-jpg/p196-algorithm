async function activateReviewedTransport(label,entries,activationPath,renderer,manifest,absentPaths,exactPaths){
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
const identity=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)});
const rendered=new Function(renderer+";return renderOriginalObjectTransport;")()({manifest_utf8:manifest.raw,manifest_identity:manifest.identity,static_parent:head},identity);
if(rendered.path!==activationPath)throw Error("Transport activation path mismatch");
const saved=await save(label+"_activation_record",rendered.content_utf8);
if(JSON.stringify(saved.identity)!==JSON.stringify(rendered.content_identity))throw Error("Transport activation identity mismatch");
const publish=new Function("tools","store","load",load("publish_reviewed_addition_code")+";return publishReviewedAddition;")(tools,store,load);
return await publish(label+"_activation",[{path:activationPath,mode:"100644",type:"blob",sha:saved.identity.git_blob}],"P196: activate reviewed "+label+" original object transport",head);
}