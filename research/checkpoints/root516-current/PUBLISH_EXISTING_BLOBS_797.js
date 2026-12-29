async function publishExistingTextFiles(key,files,message,existingPaths=[]){
 const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 if(load(key+"_published"))throw Error("Publication already complete: "+key);
 const parent=load("root198_latest_ref").object.sha,base=load("root198_latest_tree");
 const paths=Object.keys(files);if(paths.some(p=>typeof files[p]!=="string"))throw Error("All publication bodies must be exact text");
 store(key+"_files",files);
 const tree=u(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:base,tree_elements:paths.map(path=>({path,mode:"100644",type:"blob",...(existingPaths.includes(path)?{sha:H.fingerprint(files[path]).git_blob_sha1}:{content:files[path]})}))}));
 if(typeof tree.sha!=="string")throw Error("Missing created tree");
 const commit=u(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:tree.sha,message}));
 if(typeof commit.sha!=="string")throw Error("Missing created commit");
 const candidate={parent,tree:tree.sha,commit:commit.sha};store(key+"_candidate",candidate);
 const rows=await Promise.allSettled(paths.map(async path=>{const raw=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path,ref:commit.sha,encoding:"utf-8"}));const fp=H.fingerprint(files[path]);return {path,pass:raw.content===files[path]&&raw.sha===fp.git_blob_sha1,...fp};}));
 const readback=rows.map((r,i)=>r.status==="fulfilled"?r.value:{path:paths[i],pass:false,error:String(r.reason)});
 store(key+"_readback",readback);
 if(readback.some(r=>!r.pass))throw Error("Publication whole-readback incomplete: "+readback.filter(r=>!r.pass).map(r=>r.path).join(", "));
 const moved=u(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"p196-custody/f86-v163-recovery",expected_sha:parent,force:false,sha:commit.sha}));
 if(moved.success!==true)throw Error("Publication ref lease did not succeed");
 const publication={...candidate,whole_readbacks:readback.length};store(key+"_published",publication);
 store("root198_latest_ref",{ref:"refs/heads/p196-custody/f86-v163-recovery",object:{sha:commit.sha,type:"commit"}});store("root198_latest_tree",tree.sha);
 return publication;
}