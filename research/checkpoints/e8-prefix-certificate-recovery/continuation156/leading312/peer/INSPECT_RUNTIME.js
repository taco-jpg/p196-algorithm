async function inspectLeading312RuntimeBindings(){
 const Q="pg_leading312_native_genuine01_",by=load(Q+"by_role"),J=r=>JSON.parse(by[r].text),H=eval(load("RootRecoveryUtilitiesSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const resolve=eval("("+load("pg_fifth_source03_resolver").text+")"),X=J("checkout"),M=J("metadata"),P=J("packet"),O=J("current.outer"),wf=by["current.workflow"].text;
 const paths=wf.match(/          sparse-checkout: \|\n((?:            [^\n]+\n)+)/)[1].trim().split("\n").map(x=>x.trim().replace(/^\//,""));
 const checks=[],C=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 C("sparse.exact97",paths.length===97&&new Set(paths).size===97);
 C("sparse.complete_checkout_list",eq(paths,X.paths.map(p=>p.path)));
 const resolved=await resolve("6c7af421a820f617ab229d6d31aafd638551d0e1",paths,false);
 for(const p of X.paths){
  const r=resolved.leaves[p.path];
  C("runtime.leaf."+p.path,r?.sha===p.pin.git_blob&&r?.mode==="100644"&&r?.type==="blob"&&r?.size===p.pin.bytes,{expected:p.pin,actual:r});
  if(p.origin==="UNCHANGED_EXACT_ROOT153_LEAF"){
   const m=M.parent_runtime.resolved[p.path];
   C("runtime.inherited."+p.path,!!m&&m.sha===r.sha&&m.type===r.type&&m.mode===r.mode);
  }
 }
 const baselinePaths=Object.keys(M.executed_baseline_runtime.resolved);
 const baseline=await resolve("13bbdddb324b12407943d3bce8b263cb8c35f1ab",baselinePaths,false);
 for(const path of baselinePaths){const r=baseline.leaves[path],m=M.executed_baseline_runtime.resolved[path];C("baseline.executed_leaf."+path,r.sha===m.sha&&r.mode===m.mode&&r.type===m.type&&r.size===m.size);}
 const originPaths=P.source_original_graft?[P.source_original_graft.path+"/original_output/freeze/FREEZE_RECEIPT.json",P.source_original_graft.path+"/original_output/freeze/leading_three_twelve_prefix624_source.bundle"]:[];
 const origin=await resolve("6c7af421a820f617ab229d6d31aafd638551d0e1",originPaths,false);
 for(const a of O.scope.runtime_source_materialization.aliases){C("source.direct_alias."+a.path,resolved.leaves[a.path].sha===origin.leaves[a.origin_path].sha&&resolved.leaves[a.path].size===a.pin.bytes);}
 C("source.graft_root",origin.nodes[P.source_original_graft.path].sha===P.source_original_graft.tree);
 return{schema:"p196.leading312-native01-independent-runtime-canonical-bindings.v1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",checks,counts:{runtime:paths.length,baseline:baselinePaths.length,current_nodes:Object.keys(resolved.nodes).length,origin_nodes:Object.keys(origin.nodes).length},candidate:resolved,baseline,source_alias_origins:origin};
}
