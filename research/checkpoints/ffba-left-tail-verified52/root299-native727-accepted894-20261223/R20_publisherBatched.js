async function publish(c,tools,store,load,H,J,U,put) {
 const rk="R"+c.root, nk="N"+c.native, prefix="research/checkpoints/ffba-left-tail-verified52/root"+c.root+"-native"+c.native+"-accepted"+c.count+"-20261223";
 if(load(rk+":published"))throw Error("Root already published");
 store(rk+":prefix",prefix);
 await put(rk+":state",c.state,false,tools,store,load,H,J,U);
 const bindings=[["STATE.json",rk+":state"],...c.bindings];
 if(new Set(bindings.map(x=>x[0])).size!==bindings.length)throw Error("Duplicate root path");
 const files=bindings.map(([path,key])=>{const id=load(key+"Blob"),t=load(key+"Text");if(!id||!load(key+"Readback")||!Number.isSafeInteger(id.bytes)||id.bytes<0||!/^[a-f0-9]{40}$/.test(id.git_blob)||!/^[a-f0-9]{64}$/.test(id.sha256))throw Error("Missing root binding "+key);if(typeof t==="string"&&J(H.id(t))!==J(id))throw Error("Changed root binding "+key);return{path,key,...id,readback_mode:load(key+"ReadbackMode")||(typeof t==="string"?"exact-full-literal-readback":"prior-exact-full-readback-identity-retained-after-buffer-eviction")};});
 await put(rk+":index",{schema:"p196-ffba-root"+c.root+"-files/v1",files},false,tools,store,load,H,J,U);
 const entries=[...files.map(f=>({path:prefix+"/"+f.path,mode:"100644",type:"blob",sha:f.git_blob})),{path:prefix+"/FILES.json",mode:"100644",type:"blob",sha:load(rk+":indexBlob").git_blob}];store(rk+":entries",entries);
 let tree={sha:load((c.baseKey||nk)+":tree").sha}; for(let i=0;i<entries.length;i+=48){tree=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:tree.sha,tree_elements:entries.slice(i,i+48)}));store(rk+":treeBatch"+Math.floor(i/48),tree);} store(rk+":tree",tree);
 const commit=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:load((c.baseKey||nk)+":commit").sha,tree_sha:tree.sha,message:"P196: Root"+c.root+" preserves accepted"+c.count+" and complete frontier evidence"}));store(rk+":commit",commit);
 const result=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"research/ffba-head7-current627-20261223",expected_sha:load((c.baseKey||nk)+":commit").sha,sha:commit.sha,force:false}));store(rk+":published",result);
 return{commit:commit.sha,tree:tree.sha,files:entries.length,state:load(rk+":stateBlob"),index:load(rk+":indexBlob")};
}