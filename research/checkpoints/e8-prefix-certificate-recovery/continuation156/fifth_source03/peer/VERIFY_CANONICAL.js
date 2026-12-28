function verifyFifth03Canonical(C,I,h,P,B,H,G){
 const checks=[],canon=v=>JSON.stringify(H.canon(v)),eq=(a,b)=>canon(a)===canon(b);
 function ok(name,test,detail){if(!test)throw Error(name);checks.push({check:name,result:"PASS",detail});}
 const ep=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})});
 for(const[sha,t]of Object.entries(C.trees))ok("complete canonical tree "+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha&&new Set(t.tree.map(e=>e.path)).size===t.tree.length,{entries:t.tree.length});
 ok("selected candidate commit and sole fixed parent",C.candidate.sha===h.candidate.commit&&C.candidate.tree.sha===h.candidate.tree&&eq(C.candidate.parents.map(x=>x.sha),[h.candidate.parent]),h.candidate);
 ok("fixed parent identity",C.parent.sha===h.candidate.parent&&C.parent.tree.sha===h.candidate.parent_tree,{commit:C.parent.sha,tree:C.parent.tree.sha});
 ok("actually executed baseline identity",C.executed_baseline.sha===h.executed_baseline.commit&&C.executed_baseline.tree.sha===h.executed_baseline.tree,{commit:C.executed_baseline.sha,tree:C.executed_baseline.tree.sha});
 const selected=P.all_core_file_bindings.concat([{role:"packet",path:I.ids.CP+"/PACKET.json",...h.packet}]);
 ok("independently selected 98 candidate additions",selected.length===98&&eq(C.selection,selected)&&new Set(selected.map(x=>x.path)).size===98,{count:98});
 for(const r of selected)ok("selected ordinary full body "+r.path,typeof B[r.git_blob]==="string"&&eq(G.textPin(B[r.git_blob]),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}),{git_blob:r.git_blob,bytes:r.bytes});
 function overlay(before,after,selection,label){
  const sm=new Map(selection.map(x=>[x.path,x])),nodes=[],added=[];
  function rec(a,b,p){
   const aa=a?C.trees[a]:{tree:[]},bb=C.trees[b];if(!aa||!bb)throw Error("missing complete tree "+p);
   nodes.push({path:p,before:a,after:b});
   const am=new Map(aa.tree.map(e=>[e.path,e])),bm=new Map(bb.tree.map(e=>[e.path,e]));
   for(const[k,e]of am){
    const f=bm.get(k),path=p?p+"/"+k:k;
    if(!f)throw Error("deleted "+path);
    if(e.sha===f.sha)ok(label+" unchanged entry "+path,eq(ep(e),ep(f)),{sha:e.sha});
    else{ok(label+" only selected descendant changes "+path,e.type==="tree"&&f.type==="tree"&&e.mode===f.mode&&selection.some(x=>x.path.startsWith(path+"/")),{before:e.sha,after:f.sha});rec(e.sha,f.sha,path);}
   }
   for(const[k,e]of bm)if(!am.has(k)){
    const path=p?p+"/"+k:k;
    if(e.type==="tree"){ok(label+" new subtree has selected leaves "+path,e.mode==="040000"&&selection.some(x=>x.path.startsWith(path+"/")),{sha:e.sha});rec(null,e.sha,path);}
    else{const r=sm.get(path);ok(label+" exact added ordinary leaf "+path,!!r&&e.mode==="100644"&&e.type==="blob"&&e.sha===r.git_blob&&e.size===r.bytes,{sha:e.sha,bytes:e.size});added.push(path);}
   }
  }
  rec(before,after,"");
  ok(label+" no unlisted or missing additions",eq([...added].sort(),selection.map(x=>x.path).sort()),{count:added.length});
  return{nodes,added};
 }
 const main=overlay(h.candidate.parent_tree,h.candidate.tree,selected,"candidate");
 ok("candidate exact fresh overlay record",main.nodes.length===33&&eq(main.nodes,C.overlay)&&eq(main.added,C.added),{nodes:33,additions:98});
 function resolve(root,path,label){
  const parts=path.split("/");let sha=root;const chain=[];
  for(let i=0;i<parts.length;i++){
   const t=C.trees[sha];if(!t)throw Error("missing path tree "+sha);
   const e=t.tree.find(x=>x.path===parts[i]);if(!e)throw Error("missing path "+path);
   chain.push({tree:sha,component:parts[i],entry:e});
   if(i<parts.length-1){if(e.type!=="tree"||e.mode!=="040000")throw Error("non-directory "+path);sha=e.sha;}
  }
  const leaf=chain[chain.length-1].entry;
  ok(label+" regular bound file "+path,leaf.type==="blob"&&leaf.mode==="100644",{sha:leaf.sha,bytes:leaf.size});
  return{root,path,nodes:chain,leaf};
 }
 ok("runtime selector set exact and complete",C.runtime.length===129&&eq(C.runtime.map(x=>x.path).sort(),I.checkout_paths.slice().sort())&&new Set(C.runtime.map(x=>x.path)).size===129,{runtime_paths:129});
 for(const r of C.runtime){
  const fresh=resolve(h.candidate.tree,r.path,"runtime");
  ok("runtime chain independently reproduced "+r.path,eq(fresh,r)&&eq({...ep(fresh.leaf),path:r.path},ep(I.runtime_leaves[r.path])),{sha:r.leaf.sha,bytes:r.leaf.size});
 }
 const inherited=I.checkout_paths.filter(p=>!selected.some(x=>x.path===p)).sort();
 ok("101 inherited runtime paths independently derived",inherited.length===101&&eq(C.inherited_runtime.map(x=>x.path).sort(),inherited),{inherited:101,new_runtime:28});
 for(const r of C.inherited_runtime){
  const fresh=resolve(h.candidate.parent_tree,r.path,"inherited");
  const current=C.runtime.find(x=>x.path===r.path);
  ok("inherited runtime same exact current leaf "+r.path,eq(fresh,r)&&eq(ep(fresh.leaf),ep(current.leaf)),{sha:fresh.leaf.sha});
 }
 ok("baseline seven control paths",C.baseline_paths.length===7&&new Set(C.baseline_paths.map(x=>x.key)).size===7,{count:7});
 for(const r of C.baseline_paths){
  const fresh=resolve(h.executed_baseline.tree,r.path,"executed baseline");
  const pin=r.key==="packet"?h.executed_baseline.packet:I.refs["baseline_"+r.key];
  ok("baseline path matches immutable reviewed body "+r.key,eq(fresh,{root:r.root,path:r.path,nodes:r.nodes,leaf:r.leaf})&&eq(r.expected,pin)&&fresh.leaf.sha===pin.git_blob&&fresh.leaf.size===pin.bytes,{path:r.path,pin});
 }
 const source=resolve(h.candidate.parent_tree,I.ids.source_path,"current source");
 ok("ROOT154 current source body physically inherited",eq(source,C.inherited_current_source)&&source.leaf.sha===h.source.current.git_blob&&source.leaf.size===h.source.current.bytes,h.source.current);
 const child=C.author_detached,cc=child.commit;
 ok("author evidence child sole candidate parent",cc.sha===h.detached_evidence.commit&&cc.tree.sha===h.detached_evidence.tree&&eq(cc.parents.map(x=>x.sha),[h.candidate.commit]),{commit:cc.sha,tree:cc.tree.sha});
 const childRoles={author:"AUTHOR_REVIEW.json",whole:"WHOLE_CANDIDATE.json",readbacks:"FULL_ORDINARY_READBACKS.json",manifest:"FULL_GIT_INVENTORY.json",custody:"FULL_GIT_CUSTODY.json"};
 ok("author evidence adds exactly five current custody records",child.selection.length===5&&new Set(child.selection.map(x=>x.path)).size===5&&child.selection.every(r=>Object.values(childRoles).some(f=>r.path===I.ids.CP+"/"+f)),{count:5});
 for(const[k,name]of Object.entries(childRoles)){
  const r=child.selection.find(x=>x.path===I.ids.CP+"/"+name),pin=k==="readbacks"?h.full_readbacks:h[k];
  ok("author evidence current selected "+k,!!r&&r.git_blob===pin.git_blob&&r.sha256===pin.sha256&&r.bytes===pin.bytes,pin);
 }
 const childOverlay=overlay(h.candidate.tree,h.detached_evidence.tree,child.selection,"author custody");
 ok("author child exact five-file four-node overlay",childOverlay.nodes.length===4&&eq(childOverlay.nodes,child.overlay)&&eq(childOverlay.added,child.added),{nodes:4,additions:5});
 ok("no original opaque or local source metadata operation",C.original_requests===0&&C.opaque_body_reads===0&&C.LOCAL_remote_gets===0,{original_requests:0,opaque_body_reads:0,LOCAL_remote_gets:0});
 return{schema:"p196.fifth-source03-prepare-independent-canonical-checks.v1",status:"PASS",check_count:checks.length,checks,counts:{complete_trees:Object.keys(C.trees).length,candidate_additions:98,candidate_changed_nodes:33,runtime_paths:129,inherited_runtime_paths:101,baseline_paths:7,author_evidence_files:5,author_evidence_nodes:4}};
}
