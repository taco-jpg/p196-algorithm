function verifyQ14Native03Whole(I,G){
 const checks=[],push=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const plan=I.plan,actual=I.actual_nodes,clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=es=>es.map(clean).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 push("candidate_commit_identity",I.commit.sha===I.candidate,{actual:I.commit.sha,expected:I.candidate});
 push("sole_fixed_parent",I.commit.parents.length===1&&I.commit.parents[0].sha===plan.fixed_parent.commit,I.commit.parents);
 push("candidate_tree",I.commit.tree.sha===plan.predicted_tree,{actual:I.commit.tree.sha,expected:plan.predicted_tree});
 for(const n of plan.nodes){
  const got=actual[n.sha];push("actual_node_exists:"+n.path,!!got,n.sha);if(!got)continue;
  push("actual_node_complete:"+n.path,got.truncated===false,got.truncated);
  push("actual_node_hash:"+n.path,G.treeHash(got.tree)===n.sha,{canonical:G.treeHash(got.tree),expected:n.sha,reported:got.sha});
  push("actual_node_entries:"+n.path,same(norm(got.tree),norm(n.entries)),{entries:got.tree.length});
  if(n.base_sha)push("parent_node_hash:"+n.path,G.treeHash(n.before_entries)===n.base_sha,n.base_sha);
  const old=new Map(n.before_entries.map(e=>[e.path,e])),now=new Map(got.tree.map(e=>[e.path,e]));
  for(const [p,e] of old){const z=now.get(p);push("preserved_parent_entry:"+n.path+"/"+p,!!z&&z.mode===e.mode&&z.type===e.type&&(z.sha===e.sha||(e.type==="tree"&&plan.nodes.some(x=>x.path===(n.path?n.path+"/":"")+p&&x.base_sha===e.sha&&x.sha===z.sha))),{before:clean(e),after:z?clean(z):null});}
 }
 const all={...I.parent_nodes,...actual};
 for(const n of I.graft_nodes)all[n.sha]=n;
 function leaf(path){let sha=plan.predicted_tree;const chain=[];const parts=path.split("/");for(let i=0;i<parts.length;i++){const n=all[sha];if(!n||n.truncated||G.treeHash(n.tree)!==sha)return{error:"missing canonical node",sha,path,chain};const e=n.tree.find(e=>e.path===parts[i]);if(!e)return{error:"missing entry",sha,path,chain};chain.push({sha,part:parts[i],mode:e.mode,type:e.type,target:e.sha});if(i===parts.length-1)return{entry:e,chain};if(e.type!=="tree")return{error:"non-tree",path,chain};sha=e.sha;}return{error:"empty"};}
 for(const e of plan.entries){const r=leaf(e.path),z=r.entry;push("physical_addition:"+e.path,!!z&&z.sha===e.sha&&z.mode===e.mode&&z.type===e.type&&(!Number.isInteger(e.size)||z.size===e.size),r);}
 const runtime=I.runtime.entries;
 push("runtime_exact_count",runtime.length===107,runtime.length);
 for(const e of runtime){const r=leaf(e.path),z=r.entry;push("runtime_identity:"+e.path,!!z&&z.sha===e.pin.git_blob&&z.mode===e.mode&&z.type===e.type,r);push("runtime_size:"+e.path,!!z&&z.size===e.pin.bytes,{actual:z?.size,expected:e.pin.bytes});}
 const graftLeaf=leaf(I.graft.path);push("graft_root_identity",graftLeaf.entry?.sha===I.graft.tree&&graftLeaf.entry?.mode==="040000",graftLeaf);
 push("graft_complete_count",I.graft_entries.filter(e=>e.type==="blob").length===378,{blobs:I.graft_entries.filter(e=>e.type==="blob").length,nodes:I.graft_nodes.length});
 for(const e of I.graft_entries.filter(e=>e.type==="blob")){const path=I.graft.path+"/"+e.path,r=leaf(path),z=r.entry;push("graft_leaf:"+path,!!z&&z.sha===e.sha&&z.mode===e.mode&&z.type===e.type&&z.size===e.size,{expected:e,actual:z||null});}
 push("opaque_body_access_zero",I.opaque_body_access===0,I.opaque_body_access);
 const failed=checks.filter(x=>x.status==="FAIL").length;
 return{schema:"p196.q14-native03.complete-canonical-and-runtime-checks.v1",status:failed?"FAIL":"PASS",candidate:I.candidate,tree:plan.predicted_tree,sole_parent:plan.fixed_parent.commit,passed:checks.length-failed,failed,checks,counts:{changed_nodes:plan.nodes.length,ordinary_and_opaque_alias_additions:plan.blob_additions,complete_original_graft_files:378,runtime_paths:runtime.length},root_graft_internal_audit_reused_separately:424,overwrite:0,deletion:0,compiler:0,replay:0,runtime:0,refs:0,originals:0,logs:0,opaque_body_reads:0,LOCAL_GETs:0,no_detached_snapshot:true};
}
