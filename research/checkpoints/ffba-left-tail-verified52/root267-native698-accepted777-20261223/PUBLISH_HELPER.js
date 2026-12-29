async function publish(c,tools,store,load,H,J,U,put) {
 const rk="R"+c.root, nk="N"+c.native, prefix="research/checkpoints/ffba-left-tail-verified52/root"+c.root+"-native"+c.native+"-accepted"+c.count+"-20261223";
 if(load(rk+":published"))throw Error("Root already published");
 store(rk+":prefix",prefix);
 await put(rk+":state",c.state,false,tools,store,load,H,J,U);
 const bindings=[["STATE.json",rk+":state"],...c.bindings];
 if(new Set(bindings.map(x=>x[0])).size!==bindings.length)throw Error("Duplicate root path");
 const files=bindings.map(([path,key])=>{const id=load(key+"Blob"),t=load(key+"Text");if(!id||typeof t!=="string"||J(H.id(t))!==J(id)||!load(key+"Readback"))throw Error("Missing root binding "+key);return{path,key,...id};});
 await put(rk+":index",{schema:"p196-ffba-root"+c.root+"-files/v1",files},false,tools,store,load,H,J,U);
 const entries=[...files.map(f=>({path:prefix+"/"+f.path,mode:"100644",type:"blob",sha:f.git_blob})),{path:prefix+"/FILES.json",mode:"100644",type:"blob",sha:load(rk+":indexBlob").git_blob}];store(rk+":entries",entries);
 if(c.diagnosticWorkflowKey){ const dk=c.diagnosticWorkflowKey, di=load(dk+"Blob"), dt=load(dk+"Text"); if(!di||!load(dk+"Readback")||J(H.id(dt))!==J(di)||c.root!==267||c.native!==698)throw Error("Diagnostic workflow binding"); entries.push({path:".github/workflows/ffba-native698-log.yml",mode:"100644",type:"blob",sha:di.git_blob}); }
 const tree=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:load(nk+":tree").sha,tree_elements:entries}));store(rk+":tree",tree);
 const commit=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:load(nk+":commit").sha,tree_sha:tree.sha,message:"P196: Root"+c.root+" preserves accepted"+c.count+" and complete frontier evidence"}));store(rk+":commit",commit);
 const result=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"research/ffba-head7-current627-20261223",expected_sha:load(nk+":commit").sha,sha:commit.sha,force:false}));store(rk+":published",result);
 return{commit:commit.sha,tree:tree.sha,files:entries.length,state:load(rk+":stateBlob"),index:load(rk+":indexBlob")};
}