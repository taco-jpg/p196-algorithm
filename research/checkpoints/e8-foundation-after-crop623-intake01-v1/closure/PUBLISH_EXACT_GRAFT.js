async function publishAdditiveTextAndGrafts(config, files, grafts, prefix) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")");
 const repo=config.repository||"taco-jpg/p196-algorithm";
 const parent=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+config.parent}));
 if(parent.sha!==config.parent||parent.tree.sha!==config.parent_tree)throw Error("fixed parent mismatch");
 const root={children:new Map()},seen=new Set();
 for(const f of files){
  if(seen.has(f.path)||f.path.startsWith("/")||f.path.split("/").some(x=>!x||x==="."||x===".."))throw Error("unsafe or duplicate path");
  if(JSON.stringify(G.textPin(f.text))!==JSON.stringify(f.pin))throw Error("text pin "+f.path);
  seen.add(f.path);let node=root;const parts=f.path.split("/");
  for(let i=0;i<parts.length;i++){const key=parts[i];if(!node.children.has(key))node.children.set(key,i+1===parts.length?{file:f}:{children:new Map()});const ch=node.children.get(key);if(i+1===parts.length){if(ch.file!==f)throw Error("duplicate leaf");}else{if(ch.file)throw Error("file/directory collision");node=ch;}}
 }
 for(const graft of grafts){if(seen.has(graft.path)||graft.path.split("/").some(x=>!x||x==="."||x===".."))throw Error("graft collision");seen.add(graft.path);const pinned=await tr(graft.sha,true);if(pinned.sha!==graft.sha)throw Error("graft root");let node=root;const parts=graft.path.split("/");for(let i=0;i<parts.length;i++){const key=parts[i];if(node.children.has(key)&&i===parts.length-1)throw Error("graft path overlap");if(!node.children.has(key))node.children.set(key,i===parts.length-1?{graft}:{children:new Map()});const ch=node.children.get(key);if(i<parts.length-1){if(ch.file||ch.graft)throw Error("graft ancestor");node=ch;}}}
 const clean=rows=>rows.map(({path,mode,type,sha})=>({path,mode,type,sha}));
 const sort=rows=>rows.sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const nodes=[];store(prefix+"publish_progress",{status:"BUILDING_CANONICAL_TREES",parent:config.parent,paths:files.map(x=>({path:x.path,pin:x.pin})),nodes});
 async function make(node,path,oldSha){
  const old=oldSha?await tr(oldSha,true):null,before=old?clean(old.tree):[],entries=new Map(before.map(x=>[x.path,x]));
  for(const [name,child] of [...node.children].sort((a,b)=>a[0].localeCompare(b[0]))){
   const previous=entries.get(name),childPath=path?path+"/"+name:name;
   if(child.graft){if(previous)throw Error("existing graft path "+childPath);entries.set(name,{path:name,mode:"040000",type:"tree",sha:child.graft.sha});}
   else if(child.file){if(previous)throw Error("overwrite forbidden "+childPath);entries.set(name,{path:name,mode:"100644",type:"blob",sha:child.file.pin.git_blob});}
   else{if(previous&&previous.type!=="tree")throw Error("non-directory ancestor "+childPath);const sha=await make(child,childPath,previous?.sha||null);entries.set(name,{path:name,mode:"040000",type:"tree",sha});}
  }
  const expected=sort([...entries.values()]),predicted=G.treeHash(expected);
  const created=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,tree_elements:expected}));
  if(created.sha!==predicted)throw Error("tree create mismatch "+path);
  const fresh=await tr(predicted,true);
  if(JSON.stringify(sort(clean(fresh.tree)))!==JSON.stringify(expected))throw Error("fresh entries mismatch "+path);
  nodes.push({path,before_sha:oldSha,before_entries:before,sha:predicted,expected_entries:expected,fresh_complete_metadata:fresh});
  store(prefix+"publish_progress",{status:"BUILDING_CANONICAL_TREES",parent:config.parent,paths:files.map(x=>({path:x.path,pin:x.pin})),nodes});
  return predicted;
 }
 const tree=await make(root,"",config.parent_tree);
 const created=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:config.parent,tree_sha:tree,message:config.message}));
 store(prefix+"publish_progress",{status:"COMMIT_CREATED_AWAITING_READBACK",commit:created.sha,tree,parent:config.parent,nodes});
 const full=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/commits/"+created.sha}));
 if(full.sha!==created.sha||full.tree.sha!==tree||full.parents.length!==1||full.parents[0].sha!==config.parent)throw Error("commit metadata mismatch");
 const result={schema:"p196.complete-additive-detached-text-publication.v1",commit:created.sha,tree,parent:config.parent,parent_tree:config.parent_tree,parent_commit:parent,full_commit:full,nodes,files:files.map(x=>({role:x.role,path:x.path,pin:x.pin})),grafts,ref_writes:0,original_requests:0,runtime_actions:0};
 store(prefix+"publication_subject",result);store(prefix+"publish_progress",{status:"COMPLETE",commit:created.sha,tree,parent:config.parent,node_count:nodes.length});
 return result;
}
