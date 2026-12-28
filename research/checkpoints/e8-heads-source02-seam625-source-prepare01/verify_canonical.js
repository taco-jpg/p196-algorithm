function verifyHeadsCanonical(plan,commit,parent,actualTrees,graftMetadata,runtime,treeHash){
 const checks=[],pending=[],check=(name,ok,detail={})=>checks.push({check:name,result:ok?"PASS":"FAIL",detail}),min=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("commit_root",commit.tree.sha===plan.root_after,{expected:plan.root_after,actual:commit.tree.sha});
 check("sole_fixed_parent",commit.parents.length===1&&commit.parents[0].sha===parent.commit,parent);
 check("additive_parent_root",plan.root_before===parent.tree&&plan.overwrites===0&&plan.deletions===0,{});
 const nodes=new Map(plan.nodes.map(n=>[n.path,n]));
 for(const n of plan.nodes){check("predicted_canonical:"+n.path,treeHash(n.after_entries)===n.after_sha,{sha:n.after_sha});if(n.before_sha)check("old_canonical:"+n.path,treeHash(n.before_entries)===n.before_sha,{sha:n.before_sha});
  const actual=actualTrees[n.after_sha];if(!actual){pending.push({path:n.path,sha:n.after_sha});continue;}
  check("actual_canonical:"+n.path,actual.sha===n.after_sha&&!actual.truncated&&treeHash(actual.tree)===n.after_sha,{entries:actual.tree.length});
  const order=x=>x.map(min).sort((a,b)=>a.path.localeCompare(b.path));
  check("complete_node_entries:"+n.path,eq(order(actual.tree),order(n.after_entries)),{});
  for(const old of n.before_entries){const next=actual.tree.find(e=>e.path===old.path),path=n.path?n.path+"/"+old.path:old.path,child=nodes.get(path);check("old_entry_preserved:"+path,!!next&&next.mode===old.mode&&next.type===old.type&&next.sha===(child?child.after_sha:old.sha),{before:old.sha,after:next?.sha,allowed_additive_child:!!child});}
 }
 for(const f of plan.files){const j=f.path.lastIndexOf("/"),dir=j<0?"":f.path.slice(0,j),leaf=f.path.slice(j+1),node=nodes.get(dir),actual=node&&actualTrees[node.after_sha],e=actual?.tree.find(x=>x.path===leaf);
  check("ordinary_exact_leaf:"+f.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===f.pin.git_blob&&(e.size===undefined||e.size===f.pin.bytes),{pin:f.pin});
  check("ordinary_addition_only:"+f.path,!!node&&!node.before_entries.some(x=>x.path===leaf),{});
 }
 for(const g of plan.grafts){const j=g.path.lastIndexOf("/"),dir=g.path.slice(0,j),leaf=g.path.slice(j+1),n=nodes.get(dir),e=actualTrees[n.after_sha]?.tree.find(x=>x.path===leaf),md=graftMetadata[g.tree];
  check("graft_exact_identity:"+g.path,!!e&&e.type==="tree"&&e.mode==="040000"&&e.sha===g.tree,{sha:g.tree});
  check("graft_addition_only:"+g.path,!n.before_entries.some(x=>x.path===leaf),{});
  check("graft_complete_file_count:"+g.path,!!md&&md.filter(x=>x.type==="blob").length===g.files,{files:g.files});
 }
 function resolve(path){let node=actualTrees[plan.root_after],parts=path.split("/");for(let i=0;i<parts.length;i++){if(!node)return null;const e=node.tree.find(x=>x.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")return null;node=actualTrees[e.sha];}return null;}
 for(const [path,r]of Object.entries(runtime.runtime_leaves)){const e=resolve(path);check("runtime_exact_physical_binding:"+path,!!e&&e.type===r.type&&e.mode===r.mode&&e.sha===r.sha&&(e.size===undefined||e.size===r.size),{expected:r,actual:e||null});}
 check("unique_ordinary_paths",new Set(plan.files.map(x=>x.path)).size===plan.files.length,{count:plan.files.length});
 check("all131_runtime_paths",runtime.checkout_paths.length===131&&new Set(runtime.checkout_paths).size===131&&Object.keys(runtime.runtime_leaves).length===131,{});
 const failed=checks.filter(x=>x.result!=="PASS");
 return {schema:"p196.e8.heads-source02-seam625-complete-canonical-checks.v1",status:failed.length?"FAIL":pending.length?"PENDING_CANONICAL_VISIBILITY":"PASS",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,pending,checks,ordinary_additions:plan.ordinary_additions,graft_files:plan.graft_files,all_added_files:plan.added_files,changed_nodes:plan.changed_nodes,overwrites:0,deletions:0,opaque_reads:0};
}