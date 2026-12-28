(function VerifySourceWhole(e,G,H){
 const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,ok,detail)=>checks.push({check:name,result:ok?"PASS":"FAIL",detail});
 const norm=a=>a.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("fixed_parent",e.parent.sha===e.fixed_parent.commit&&e.parent.tree.sha===e.fixed_parent.tree,e.fixed_parent);
 ck("candidate_parent_and_tree",e.current.parents.length===1&&e.current.parents[0].sha===e.fixed_parent.commit&&e.current.tree.sha===e.plan.root_after,e.current.sha);
 ck("full_candidate_scope",e.plan.added_files===44&&e.plan.changed_nodes===10&&e.plan.overwrites===0&&e.plan.deletions===0,{files:e.plan.added_files,nodes:e.plan.changed_nodes});
 for(const n of e.plan.nodes){
  ck("before_tree_hash:"+n.path,n.before_sha===null?n.before_entries.length===0:G.treeHash(n.before_entries)===n.before_sha,n.before_sha);
  ck("after_tree_hash:"+n.path,G.treeHash(n.after_entries)===n.after_sha,n.after_sha);
  const r=n.created_tree_readback;ck("complete_current_tree_readback:"+n.path,!!r&&!r.truncated&&r.sha===n.after_sha&&same(norm(r.tree),norm(n.after_entries)),n.after_sha);
  const before=new Map(n.before_entries.map(x=>[x.path,x])),after=new Map(n.after_entries.map(x=>[x.path,x])),updates=new Map(n.updates.map(x=>[x.path,x]));
  ck("exact_additive_node:"+n.path,after.size===new Set([...before.keys(),...updates.keys()]).size&&[...after].every(([k,v])=>same(norm([v])[0],norm([updates.get(k)||before.get(k)])[0])),{before:before.size,after:after.size,updates:updates.size});
  ck("no_blob_overwrite:"+n.path,[...updates].every(([k,v])=>!before.has(k)||(before.get(k).type==="tree"&&v.type==="tree")),n.path);
 }
 const nodes=new Map(e.plan.nodes.map(x=>[x.path,x]));
 for(const f of e.plan.files){const dir=f.path.slice(0,f.path.lastIndexOf("/")),name=f.path.slice(f.path.lastIndexOf("/")+1),row=nodes.get(dir)?.created_tree_readback.tree.find(x=>x.path===name);ck("exact_candidate_leaf:"+f.path,!!row&&row.mode===f.mode&&row.type===f.type&&row.sha===f.pin.git_blob&&row.size===f.pin.bytes,f.pin);ck("checkpoint_scope:"+f.path,f.path.startsWith(e.checkpoint+"/"),e.checkpoint);}
 ck("no_target_runtime_action",e.actions.originals===0&&e.actions.compiler===0&&e.actions.replay===0&&e.actions.runtime===0&&e.actions.refs===0,e.actions);
 return {schema:"p196.e8-phase-nine-seventh-source02.whole-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS_COMPLETE_ADDITIVE_SOURCE_CANDIDATE":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.result==="PASS").length,failed:checks.filter(x=>x.result==="FAIL").length,checks};
})