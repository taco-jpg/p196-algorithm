async function collectPrefixCandidateMetadata(F,commits,getTree,G){
 const P=F.SOURCE_PACKET.value,C=F.CHECKOUT.value,B=F.BASELINE_OUTER.value;
 const trees={},promises=new Map();
 async function fresh(sha){
  if(!sha)return{sha:null,tree:[]};
  if(!promises.has(sha))promises.set(sha,(async()=>{const t=await getTree(sha,true);trees[sha]=t;return t;})());
  return promises.get(sha);
 }
 const additions=P.members.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.git_blob}));
 additions.push(...["SOURCE_PACKET","CORE_INVENTORY"].map(r=>({path:F[r].path,mode:"100644",type:"blob",sha:F[r].pin.git_blob})));
 additions.push({path:P.complete_original_subtree.path,mode:"040000",type:"tree",sha:P.complete_original_subtree.sha});
 const trie={kids:{}};
 for(const e of additions){let n=trie;const ps=e.path.split("/");for(let i=0;i<ps.length;i++){const name=ps[i];if(!n.kids[name])n.kids[name]={kids:{}};n=n.kids[name];if(i===ps.length-1){if(n.entry)throw Error("Duplicate addition");n.entry=e;}}}
 const predicted=[];
 async function build(sha,n,dir){
  const before=await fresh(sha),es=before.tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}));
  const tasks=Object.entries(n.kids).map(async([name,child])=>{
   const existing=es.find(x=>x.path===name);
   if(child.entry){if(existing)throw Error("Unapproved overwrite: "+dir+"/"+name);if(Object.keys(child.kids).length)throw Error("Nested leaf conflict");return{path:name,mode:child.entry.mode,type:child.entry.type,sha:child.entry.sha};}
   if(existing&&existing.type!=="tree")throw Error("Non-tree parent");
   return{path:name,mode:"040000",type:"tree",sha:await build(existing?.sha,child,dir?dir+"/"+name:name)};
  });
  const results=await Promise.allSettled(tasks);for(const r of results){if(r.status!=="fulfilled")throw r.reason;const i=es.findIndex(x=>x.path===r.value.path);if(i<0)es.push(r.value);else es[i]=r.value;}
  const after=G.treeHash(es); predicted.push({directory:dir,before_sha:sha??null,after_sha:after,before_entries:before.tree,expected_entries:es,changed_children:Object.keys(n.kids).sort()});
  return after;
 }
 const predictedRoot=await build(P.fixed_parent.tree,trie,"");
 for(let i=0;i<predicted.length;i+=5){
  const rs=await Promise.allSettled(predicted.slice(i,i+5).map(n=>fresh(n.after_sha)));
  for(const r of rs)if(r.status!=="fulfilled")throw r.reason;
 }
 async function resolve(root,path){
  let sha=root,chain=[];const parts=path.split("/");
  for(let i=0;i<parts.length;i++){
   const t=await fresh(sha),e=t.tree.find(x=>x.path===parts[i]);chain.push({tree:sha,name:parts[i],entry:e??null});
   if(!e)return{path,exists:false,chain};
   if(i===parts.length-1)return{path,exists:true,entry:e,chain};
   if(e.type!=="tree")return{path,exists:false,chain};sha=e.sha;
  }
 }
 const runtime=[];
 for(let i=0;i<C.paths.length;i+=6){const rs=await Promise.allSettled(C.paths.slice(i,i+6).map(p=>resolve(predictedRoot,p)));for(const r of rs){if(r.status!=="fulfilled")throw r.reason;runtime.push(r.value);}}
 const baselinePaths=[B.runner.path,B.workflow_path,...Object.values(B.helpers).map(x=>x.path),B.result_intake.controller_path,B.result_intake.plan.path,"research/ci/e8_four_edge_after_crop623_intake01_v1/plan.json"];
 const baseline=[];
 for(let i=0;i<baselinePaths.length;i+=6){const rs=await Promise.allSettled([...new Set(baselinePaths)].slice(i,i+6).map(p=>resolve("a75e5c0a21812444e980b659513a64b70f12d07a",p)));for(const r of rs){if(r.status!=="fulfilled")throw r.reason;baseline.push(r.value);}}
 const graft=await resolve(predictedRoot,P.complete_original_subtree.path);
 const unflushed=[];for(const r of F.RECONSTRUCTION.value.prepared_unflushed)unflushed.push(await resolve(predictedRoot,r.path));
 return{schema:"p196.prefix-clock-crop624.independent-fresh-metadata.v1",commits,additions,predicted_root:predictedRoot,predicted_nodes:predicted,runtime,baseline,graft,unflushed,trees};
}