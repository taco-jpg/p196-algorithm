(function verifyDetachedEvidence(I,B,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(id,x,detail=null)=>checks.push({id,status:x?"PASS":"FAIL",detail});
 const O=I.overlay,C=I.commit,expected=new Map(I.additions.map(x=>[x.path,x])),nodes=new Map(O.nodes.map(x=>[x.path,x]));
 ck("commit_exact",C.sha===I.expected_commit&&C.tree.sha===O.after_tree&&eq(C.parents.map(x=>x.sha),[I.sole_parent]));
 ck("overlay_root_exact",O.base_tree===I.base_tree&&O.after_tree===I.after_tree);
 ck("no_collection_failure",O.failures.length===0);ck("exact_addition_count",O.changes.length===expected.size&&expected.size===I.additions.length);
 for(const n of O.nodes){
  for(const [side,t]of [["before",n.before],["after",n.after]])if(t)ck("canonical:"+side+":"+n.path,t.truncated===false&&G.treeHash(t.tree)===t.sha);
  if(n.path==="")ck("complete_root",n.before?.sha===O.base_tree&&n.after.sha===O.after_tree);
  else {const a=n.path.split("/"),b=a.pop(),p=nodes.get(a.join("/")),e=p?.after.tree.find(x=>x.path===b);ck("parent_link:"+n.path,!!e&&e.type==="tree"&&e.sha===n.after.sha);}
  const bm=new Map((n.before?.tree||[]).map(x=>[x.path,x])),am=new Map(n.after.tree.map(x=>[x.path,x]));
  for(const[k,b]of bm){const a=am.get(k),p=n.path?n.path+"/"+k:k;ck("no_delete:"+p,!!a);if(a&&a.sha===b.sha)ck("unchanged_entry:"+p,a.mode===b.mode&&a.type===b.type&&a.size===b.size);}
  for(const[k,a]of am){const b=bm.get(k),p=n.path?n.path+"/"+k:k;if(b&&a.sha===b.sha&&a.mode===b.mode&&a.type===b.type)continue;const e=expected.get(p);if(e){ck("exact_added_leaf:"+p,!b&&a.mode==="100644"&&a.type==="blob"&&a.sha===e.pin.git_blob&&a.size===e.pin.bytes);const s=B[e.pin.git_blob]?.text;ck("full_readback:"+p,typeof s==="string"&&eq(G.textPin(s),e.pin));}else{const child=nodes.get(p);ck("only_expected_directory_change:"+p,a.type==="tree"&&a.mode==="040000"&&!!child&&child.before?.sha===(b?.sha)&&child.after.sha===a.sha);}}
 }
 for(const e of I.additions){const c=O.changes.find(x=>x.path===e.path);ck("complete_scope:"+e.path,!!c&&!c.before&&c.after.sha===e.pin.git_blob);}
 const f=checks.filter(x=>x.status==="FAIL");return{schema:"p196.independent-detached-evidence-verification.v1",status:f.length?"FAIL":"PASS",subject:I.subject,commit:C.sha,tree:C.tree.sha,sole_parent:I.sole_parent,checks,pass:checks.length-f.length,fail:f.length,failures:f,full_nodes:O.nodes.length,additions:I.additions.length,ref_actions:0,runtime_actions:0,original_requests:0};
})