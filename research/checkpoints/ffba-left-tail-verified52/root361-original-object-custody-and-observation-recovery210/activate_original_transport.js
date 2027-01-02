async function activateTransportOnce(key) {
 const label="transport7_"+key,repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
 if(!["04","05","06","07","08","09","Safe"].includes(key))throw Error("Unselected transport");
 if(load(label+"_activation_publication"))throw Error("Transport already activated");
 const R=load("transport7_records"),F=load(label+"_frozen"),row=R[key+".target"].data;
 const ref=await tools.mcp__codex_apps__github_fetch({url:base+"/git/ref/heads/main"});if(ref.isError)throw Error("Static parent");const parent=JSON.parse(ref.structuredContent.content).object.sha;
 const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),id=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)});
 const leaves=[[row.prefix+"/transport.py",R[key+".controller"]],[row.prefix+"/MANIFEST.json",F],[row.workflow_path,R[key+".workflow"]]];
 const results=await Promise.allSettled(leaves.map(async([path,file])=>{const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path,ref:parent,encoding:"utf-8"});if(r.isError||r.structuredContent.content!==file.raw||r.structuredContent.sha!==file.identity.git_blob||JSON.stringify(id(r.structuredContent.content))!==JSON.stringify(file.identity))throw Error("Static bytes "+path);return{path,identity:file.identity};}));
 for(const r of results)if(r.status!=="fulfilled")throw r.reason;
 const value={...R[key+".activation_template"].data,static_parent:parent,manifest:F.identity};
 if(Object.keys(value).length!==8||value.max_attempts!==1||value.read_original_artifact_once!==true)throw Error("Activation schema");
 const save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
 const record=await save(label+"_activation_record",value);store(label+"_static_readback",{parent,leaves:results.map(x=>x.value)});
 const pub=new Function("tools","store","load",load("publish_reviewed_tree_addition_code")+";return publishReviewedTreeAddition;")(tools,store,load);
 const p=await pub(label+"_activation",[{path:row.prefix+"/ACTIVATE.json",mode:"100644",type:"blob",sha:record.identity.git_blob}],"Activate one exact original object transport "+key,parent);
 store(label+"_activation_publication",p);return{key,head:p.head,parent:p.parent,record:record.identity};
}