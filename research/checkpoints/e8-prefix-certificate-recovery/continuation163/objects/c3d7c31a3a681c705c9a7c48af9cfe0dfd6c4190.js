function VerifySeventhPeerPublication(P,H,G){
 const checks=[],ck=(id,ok,detail=null)=>checks.push({check:id,result:ok?"PASS":"FAIL",detail}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const clean=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}),sort=xs=>xs.map(clean).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 ck("sole_unchanged_candidate_parent",P.commit.parents.length===1&&P.commit.parents[0].sha===P.parent&&P.parent==="75725a49f33d25262af3ab7eb760561cb2671c31"&&P.commit.tree.sha===P.tree,{commit:P.commit.sha,parent:P.parent,tree:P.tree});
 const nodes=new Map(P.nodes.map(x=>[x.path,x]));
 ck("six_complete_nodes",nodes.size===6&&nodes.get("").sha===P.tree&&nodes.get("").before_sha===P.parent_tree,{nodes:nodes.size});
 ck("fifteen_unique_evidence_paths",P.selected.length===15&&new Set(P.selected.map(x=>x.path)).size===15&&P.selected.every(x=>x.mode==="100644"&&x.type==="blob"&&x.path.startsWith(P.checkpoint+"/")),15);
 for(const node of P.nodes){const before=node.before_entries,after=node.fresh_complete_metadata.tree,old=new Map(before.map(x=>[x.path,clean(x)])),cur=new Map(after.map(x=>[x.path,clean(x)])),expected=new Map(old),prefix=node.path?node.path+"/":"",touched=new Set();
  ck("complete_before:"+node.path,node.before_sha?G.treeHash(before)===node.before_sha:before.length===0,{sha:node.before_sha});
  ck("complete_after:"+node.path,node.fresh_complete_metadata.sha===node.sha&&!node.fresh_complete_metadata.truncated&&G.treeHash(after)===node.sha,{sha:node.sha});
  for(const f of P.selected){if(!f.path.startsWith(prefix))continue;const rel=f.path.slice(prefix.length);if(rel.includes("/"))continue;ck("new_peer_file:"+f.path,!old.has(rel)&&eq(cur.get(rel),{path:rel,mode:"100644",type:"blob",sha:f.pin.git_blob}),f.pin);const actual=after.find(x=>x.path===rel);ck("exact_peer_file_bytes:"+f.path,actual?.size===f.pin.bytes,{size:actual?.size});expected.set(rel,{path:rel,mode:"100644",type:"blob",sha:f.pin.git_blob});touched.add(rel);}
  for(const child of P.nodes){if(child.path===node.path||!child.path.startsWith(prefix))continue;const rel=child.path.slice(prefix.length);if(!rel||rel.includes("/"))continue;ck("linked_child:"+child.path,(old.get(rel)?.sha||null)===child.before_sha&&cur.get(rel)?.sha===child.sha&&cur.get(rel)?.type==="tree",{before:child.before_sha,after:child.sha});expected.set(rel,{path:rel,mode:"040000",type:"tree",sha:child.sha});touched.add(rel);}
  ck("exact_full_overlay:"+node.path,eq(sort([...expected.values()]),sort(after))&&eq(sort(node.expected_entries),sort(after)),{entries:after.length});
  for(const x of before)if(!touched.has(x.path))ck("unselected_unchanged:"+prefix+x.path,eq(clean(x),cur.get(x.path)),clean(x));
 }
 ck("restricted_actions_zero",P.actions.refs===0&&P.actions.originals===0&&P.actions.runtime===0&&P.actions.opaque===0&&P.actions.LOCAL_GET===0,P.actions);
 return{schema:"p196.e8.seventh-native01-genuine-publication-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS":"FAIL",count:checks.length,failed:checks.filter(x=>x.result!=="PASS").length,checks};
}
