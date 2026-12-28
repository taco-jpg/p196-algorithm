function verifyLeading312Whole(I,treeHash){
 const checks=[];const test=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const E=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const entries=a=>a.map(E).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const K=I.candidate,T=I.intent,C=I.checkout;
 test("candidate.identity",K.metadata.sha===K.commit,K.commit);
 test("candidate.tree",K.metadata.tree.sha===K.tree&&K.tree===T.expected_tree,K.tree);
 test("candidate.sole_parent",K.metadata.parents.length===1&&K.metadata.parents[0].sha===K.parent,K.metadata.parents.map(x=>x.sha));
 test("parent.identity",I.parent.sha===K.parent,I.parent.sha);
 test("parent.tree",I.parent.tree.sha===T.base_tree&&T.base_tree===C.parent_tree,T.base_tree);
 test("intent.additive",T.overwrites===0&&T.deletions===0&&T.unlisted_changes===0,{overwrites:T.overwrites,deletions:T.deletions,unlisted_changes:T.unlisted_changes});
 test("counts.ordinary",T.ordinary_additions===I.files.length&&I.files.length===78,I.files.length);
 test("counts.graft",T.direct_tree_aliases.length===1&&T.direct_tree_aliases[0].path===C.input_graft.path&&T.direct_tree_aliases[0].sha===C.input_graft.tree,T.direct_tree_aliases);
 test("counts.changed_nodes",T.nodes.length===34&&I.changed_nodes.length===34,{intent:T.nodes.length,fresh:I.changed_nodes.length});
 test("unique.files",new Set(I.files.map(x=>x.path)).size===I.files.length,I.files.length);
 test("unique.changed_nodes",new Set(T.nodes.map(x=>x.path)).size===T.nodes.length,T.nodes.length);
 const ns=Object.fromEntries(T.nodes.map(n=>[n.path,n]));
 for(const n of T.nodes){
  const f=I.changed_nodes.find(x=>x.path===n.path);
  test("node.fresh."+n.path,!!f&&f.sha===n.expected_sha,f?.sha);
  test("node.expected_hash."+n.path,treeHash(n.expected_entries)===n.expected_sha,n.expected_sha);
  test("node.actual_hash."+n.path,!!f&&treeHash(f.entries)===n.expected_sha,n.expected_sha);
  test("node.full_entries."+n.path,!!f&&eq(entries(n.expected_entries),entries(f.entries)),n.expected_entries.length);
  test("node.base."+n.path,n.base_sha===null?n.base_entries.length===0:treeHash(n.base_entries)===n.base_sha,n.base_sha);
  const before=Object.fromEntries(n.base_entries.map(E).map(x=>[x.path,x]));
  const after=Object.fromEntries(n.expected_entries.map(E).map(x=>[x.path,x]));
  for(const b of n.base_entries){
   const full=n.path?n.path+"/"+b.path:b.path,a=after[b.path],child=ns[full];
   test("preserve."+full,!!a&&(eq(E(b),a)||(b.type==="tree"&&a.type==="tree"&&a.mode===b.mode&&child?.base_sha===b.sha&&child.expected_sha===a.sha)),{old:E(b),current:a});
  }
  for(const a of n.expected_entries){
   if(before[a.path])continue;
   const full=n.path?n.path+"/"+a.path:a.path,add=T.additions.find(x=>x.path===full),child=ns[full];
   test("addition.qualified."+full,!!add?eq(E(add),{...E(a),path:full}):a.type==="tree"&&child?.base_sha===null&&child.expected_sha===a.sha,{path:full,sha:a.sha,type:a.type});
  }
 }
 for(const n of I.resolution.nodes)test("resolution.node_hash."+n.path,treeHash(n.entries)===n.sha,n.sha);
 for(const f of I.files){
  const r=I.resolution.resolved[f.path],a=T.additions.find(x=>x.path===f.path);
  test("file."+f.path,!!r&&r.type==="blob"&&r.mode==="100644"&&r.sha===f.git_blob&&r.size===f.bytes&&a?.sha===f.git_blob,{sha:r?.sha,bytes:r?.size});
 }
 const runtime=[...C.inherited,...C.graft,...C.current];
 test("runtime.count",runtime.length===121&&C.path_count===121&&C.exact_paths.length===121,runtime.length);
 test("runtime.partition",C.inherited.length===23&&C.graft.length===68&&C.current.length===30,{inherited:C.inherited.length,graft:C.graft.length,current:C.current.length});
 test("runtime.exact_set",eq([...C.exact_paths].sort(),runtime.map(x=>x.path).sort()),C.exact_paths.length);
 for(const f of runtime){const r=I.resolution.resolved[f.path];test("runtime."+f.path,!!r&&r.type==="blob"&&r.mode==="100644"&&r.sha===f.git_blob&&r.size===f.bytes,{sha:r?.sha,bytes:r?.size,opaque:!!f.opaque});}
 const g=I.resolution.resolved[C.input_graft.path];
 test("input_graft.exact",g?.type==="tree"&&g.sha===C.input_graft.tree&&C.input_graft.files===151,{tree:g?.sha,files:C.input_graft.files});
 test("input_graft.prior_audit",C.input_graft.ordinary_root_audit.git_blob===I.original_audit.git_blob,I.original_audit);
 test("source_freeze.pending",C.actual_new_source_commit===null&&C.actual_new_source_tree===null&&C.actual_new_source_bundle===null,"No preparation execution or actual source freeze is asserted");
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196.e8-leading312-sourceprepare-author-whole-checks.v1",status:failures.length?"FAIL":"PASS",count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,original_requests:0,opaque_body_reads:0,local_source_gets:0,compiler_calls:0,ref_writes:0,runtime_actions:0};
}
