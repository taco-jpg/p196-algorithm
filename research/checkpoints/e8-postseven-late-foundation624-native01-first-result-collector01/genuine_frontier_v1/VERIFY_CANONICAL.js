function verifyPostLateCanonical(C,h,P,BP,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})});
 function ok(n,t,d){if(!t)throw Error(n);checks.push({check:n,result:"PASS",detail:d});}
 for(const[sha,t]of Object.entries(C.trees))ok("complete canonical node "+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha&&new Set(t.tree.map(e=>e.path)).size===t.tree.length,{entries:t.tree.length});
 ok("candidate sole fixed ROOT155 parent",C.candidate.sha===h.candidate&&C.candidate.tree.sha===h.tree&&eq(C.candidate.parents.map(x=>x.sha),[h.sole_parent]),{commit:h.candidate,tree:h.tree,parent:h.sole_parent});
 ok("fixed parent complete identity",C.parent.sha===h.sole_parent&&C.parent.tree.sha===h.parent_tree&&P.fixed_parent.commit===h.sole_parent&&P.fixed_parent.tree===h.parent_tree,{commit:h.sole_parent,tree:h.parent_tree});
 ok("executed baseline complete commit identity",C.executed_baseline.sha===h.baseline.commit&&C.executed_baseline.tree.sha===h.baseline.tree,h.baseline);
 ok("author child sole selected candidate parent",C.author_child.sha===h.detached.commit&&C.author_child.tree.sha===h.detached.tree&&eq(C.author_child.parents.map(x=>x.sha),[h.candidate]),{commit:h.detached.commit,tree:h.detached.tree});
 const pin=r=>({git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}),sel=P.payloads.map(r=>({path:r.path,pin:pin(r)})).concat([{path:P.checkpoint+"/PACKET.json",pin:h.packet}]);
 function overlay(before,after,selection,label){
  const sm=new Map(selection.map(r=>[r.path,r.pin])),nodes=[],added=[];
  function rec(a,b,p){
   const aa=a?C.trees[a]:{tree:[]},bb=C.trees[b];if(!aa||!bb)throw Error("missing complete node "+p);
   nodes.push({path:p,before:a,after:b});const am=new Map(aa.tree.map(e=>[e.path,e])),bm=new Map(bb.tree.map(e=>[e.path,e]));
   for(const[k,e]of am){const f=bm.get(k),path=p?p+"/"+k:k;if(!f)throw Error("deletion "+path);
    if(e.sha===f.sha)ok(label+" exact unchanged entry "+path,eq(entry(e),entry(f)),{sha:e.sha});
    else{ok(label+" selected descendant only "+path,e.type==="tree"&&f.type==="tree"&&e.mode===f.mode&&selection.some(r=>r.path.startsWith(path+"/")),{before:e.sha,after:f.sha});rec(e.sha,f.sha,path);}
   }
   for(const[k,e]of bm)if(!am.has(k)){const path=p?p+"/"+k:k;
    if(e.type==="tree"){ok(label+" selected new directory "+path,e.mode==="040000"&&selection.some(r=>r.path.startsWith(path+"/")),{sha:e.sha});rec(null,e.sha,path);}
    else{const r=sm.get(path);ok(label+" exact added leaf "+path,!!r&&e.sha===r.git_blob&&e.size===r.bytes&&e.type==="blob"&&e.mode==="100644",{sha:e.sha,bytes:e.size});added.push(path);}
   }
  }
  rec(before,after,"");ok(label+" no missing or extra added leaf",eq(added.slice().sort(),selection.map(r=>r.path).sort()),{files:added.length});return{nodes,added,selection};
 }
 ok("current selection derives from complete packet",sel.length===22&&eq(sel,C.main.selection)&&new Set(sel.map(r=>r.path)).size===22,{count:22});
 const main=overlay(h.parent_tree,h.tree,sel,"candidate");
 ok("complete 22-file ten-node candidate overlay",main.nodes.length===10&&eq(main,C.main),{additions:22,nodes:10});
 const childSel=[["WHOLE.json",h.whole],["FULL_READBACKS.json",h.readbacks],["MANIFEST.json",h.manifest],["CUSTODY.json",h.custody]].map(([n,pin])=>({path:P.checkpoint+"/closure/"+n,pin}));
 const child=overlay(h.tree,h.detached.tree,childSel,"author closure");
 ok("complete four-file five-node author evidence overlay",child.nodes.length===5&&eq(child,C.child),{additions:4,nodes:5});
 function resolve(root,path,pin,retained,label){
  let sha=root;const ps=path.split("/"),nodes=[];
  for(let i=0;i<ps.length;i++){const t=C.trees[sha];if(!t)throw Error("missing path tree "+sha);const e=t.tree.find(x=>x.path===ps[i]);if(!e)throw Error("missing "+path);nodes.push({tree:sha,component:ps[i],entry:e});if(i<ps.length-1){if(e.type!=="tree"||e.mode!=="040000")throw Error("path directory "+path);sha=e.sha;}}
  const leaf=nodes.at(-1).entry;ok(label+" exact complete path "+path,eq({root,path,expected:pin,nodes,leaf},retained)&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes&&leaf.type==="blob"&&leaf.mode==="100644",{pin});
 }
 resolve(h.tree,P.runtime_checkout_paths[0],h.publisher,C.runtime,"runtime");
 resolve(h.tree,h.workflow,h.workflow_pin,C.workflow,"workflow");
 const bpin=pin(P.payloads.find(r=>r.path.endsWith("/baseline/PACKET.json")));
 const expected=[[BP.runtime_checkout_paths[0],h.baseline.publisher],[BP.workflow,h.baseline.workflow],[BP.checkpoint+"/PACKET.json",bpin]];
 ok("baseline three complete selected paths",C.baseline.length===3,{paths:expected.map(x=>x[0])});
 expected.forEach(([path,pin],i)=>resolve(h.baseline.tree,path,pin,C.baseline[i],"executed baseline"));
 ok("no original opaque or local source metadata action",C.original_requests===0&&C.opaque_body_reads===0&&C.LOCAL_remote_gets===0,{originals:0,opaque:0,LOCAL:0});
 return{schema:"p196.postlate-native01-collector-independent-canonical-checks.v1",status:"PASS",check_count:checks.length,checks,counts:{complete_nodes:Object.keys(C.trees).length,candidate_additions:22,candidate_changed_nodes:10,runtime_paths:1,baseline_paths:3,author_evidence_additions:4,author_evidence_nodes:5}};
}
