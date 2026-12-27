async function verifyCandidateWhole(){
 const cfg=load(N+"cfg"),candidate=load(N+"candidate"),pred=load(N+"tree_prediction"),actual=load(N+"fresh_candidate_nodes"),files=load(N+"candidate_entries"),rt=load(N+"runtime_contract");
 const checks=[],leafBindings=[],runtimeBindings=[],observedByPath=new Map(actual.map(x=>[x.path,x.node]));
 const canon=x=>JSON.stringify(H.canon(x));
 const clean=xs=>xs.map(({path,mode,type,sha,size})=>({path,mode,type,sha,...(size===undefined?{}:{size})})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 function ck(check,ok,detail){checks.push({check,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(check);}
 ck("candidate_exact_single_parent",load(N+"candidate_metadata").parents.length===1&&load(N+"candidate_metadata").parents[0].sha===cfg.parent,candidate);
 ck("root_tree_exact_prediction",candidate.tree===pred.predicted_tree,{observed:candidate.tree,predicted:pred.predicted_tree});
 ck("62_unique_additive_paths",files.length===62&&new Set(files.map(x=>x.path)).size===62,{count:files.length});
 ck("27_complete_fresh_nodes",actual.length===27&&new Set(actual.map(x=>x.path)).size===27,{count:actual.length});
 for(const node of pred.nodes){
  const got=observedByPath.get(node.path);
  ck("fresh_canonical:"+node.path,got?.complete===true&&G.treeHash(got.entries)===node.new_sha,{sha:got?.sha,entry_count:got?.entries.length});
  ck("full_entry_set:"+node.path,canon(clean(got.entries))===canon(clean(node.new_entries)),{old_sha:node.old_sha,new_sha:node.new_sha,old_entries:node.old_entries.length,new_entries:node.new_entries.length});
  const newBy=new Map(got.entries.map(e=>[e.path,e]));
  for(const old of node.old_entries){
   const cur=newBy.get(old.path),full=node.path?node.path+"/"+old.path:old.path;
   ck("parent_entry_retained:"+full,!!cur&&cur.mode===old.mode&&cur.type===old.type,{old,current:cur});
   if(cur.sha!==old.sha)ck("only_listed_directory_changes:"+full,old.type==="tree"&&pred.nodes.some(n=>n.path===full&&n.old_sha===old.sha&&n.new_sha===cur.sha),{old_sha:old.sha,new_sha:cur.sha});
  }
 }
 for(const f of files){
  const got=await resolve(candidate.tree,f.path);
  ck("added_leaf_exact:"+f.path,got.exists&&got.type==="blob"&&got.mode==="100644"&&got.sha===f.git_blob&&got.size===f.bytes,{expected:f,observed:{sha:got.sha,mode:got.mode,type:got.type,bytes:got.size}});
  leafBindings.push({...f,chain:got.chain});
 }
 const allBy=new Map([...rt.inherited_bindings,...files].map(f=>[f.path,f]));
 ck("117_explicit_unique_runtime_selectors",rt.selected_paths.length===117&&new Set(rt.selected_paths).size===117,{count:rt.selected_paths.length});
 for(const path of rt.selected_paths){
  const want=allBy.get(path);if(!want)throw Error("Unbound selector "+path);
  const got=await resolve(candidate.tree,path);
  ck("runtime_leaf_exact:"+path,got.exists&&got.sha===want.git_blob&&got.type==="blob"&&got.mode==="100644"&&got.size===want.bytes,{expected:want.git_blob,observed:got.sha,bytes:got.size,opaque:want.opaque===true});
  runtimeBindings.push({path,git_blob:want.git_blob,sha256:want.sha256,bytes:want.bytes,opaque:want.opaque===true,body_read:want.opaque!==true,chain:got.chain});
 }
 ck("runtime_inherited85_new32",runtimeBindings.filter(x=>rt.inherited_bindings.some(z=>z.path===x.path)).length===85&&runtimeBindings.filter(x=>files.some(z=>z.path===x.path)).length===32,{inherited:85,new:32});
 ck("four_current_maintenance_aliases_selected",files.filter(x=>x.role==="maintenance_alias").length===4&&files.filter(x=>x.role==="maintenance_alias").every(x=>rt.selected_paths.includes(x.path)),{aliases:files.filter(x=>x.role==="maintenance_alias").map(x=>x.path)});
 const opaque=runtimeBindings.filter(x=>x.opaque),parts=load(N+"parts_bindings");
 ck("71_opaque_leaves_metadata_only",opaque.length===71&&parts.length===70&&parts.every(p=>opaque.some(o=>o.path===p.path&&o.git_blob===p.git_blob)),{opaque_leaf_count:opaque.length,saved_part_count:parts.length,other_opaque_leaves:opaque.filter(o=>!parts.some(p=>p.path===o.path)),opaque_body_reads:0});
 return {schema:"e8-prefix-clock-crop623-preparer-complete-additive-tree-readback-v1",status:"PASS_EXACT_ADDITIVE_TREE_AND_ALL_RUNTIME_LEAVES_SOURCE_ONLY",candidate,source_packet:load(N+"saved_SOURCE_PACKET"),fixed_parent:load(N+"parent_metadata"),candidate_metadata:load(N+"candidate_metadata"),additive_files:files,addition_count:files.length,changed_node_count:pred.nodes.length,complete_nodes:pred.nodes.map(n=>({...n,fresh_observed:observedByPath.get(n.path)})),leaf_bindings:leafBindings,runtime_bindings:runtimeBindings,runtime_count:117,inherited_runtime_count:85,new_runtime_count:32,opaque_leaf_count:71,saved_part_count:70,check_count:checks.length,checks,failures:[],unlisted_changes:[],overwrites:[],deletions:[],opaque_body_reads:0,original_requests:0,local_source_commit_reads:0,runtime_actions:0,ref_actions:0};
}
