(function verifyAdditiveCanonical(I,G){
 const checks=[],pending=[],ck=(id,v)=>checks.push({id,pass:!!v});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const sort=es=>es.map(norm).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 ck("candidate.commit",I.commit.sha===I.candidate.commit);
 ck("candidate.tree",I.commit.tree.sha===I.candidate.tree&&I.plan.tree===I.candidate.tree);
 ck("candidate.parent",I.commit.parents.length===1&&I.commit.parents[0].sha===I.candidate.parent&&I.candidate.parent===I.plan.parent.commit);
 ck("parent.tree",I.parent_commit.sha===I.plan.parent.commit&&I.parent_commit.tree.sha===I.plan.parent.tree);
 const seenPaths=new Set(),oldNodes={},newNodes={},byNew={};
 for(const n of I.plan.nodes){
  ck("plan."+n.path+".unique",!seenPaths.has(n.path));seenPaths.add(n.path);
  ck("plan."+n.path+".new_hash",G.treeHash(n.entries)===n.new_tree);
  ck("plan."+n.path+".unique_children",new Set(n.entries.map(x=>x.path)).size===n.entries.length&&n.entries.every(x=>!x.path.includes("/")));
  byNew[n.new_tree]=n;
  if(n.old_tree){ck("plan."+n.path+".old_hash",G.treeHash(n.old_entries)===n.old_tree);oldNodes[n.old_tree]=n.old_entries;}
  const r=I.actual_trees[n.new_tree];
  if(!r){pending.push({path:n.path,sha:n.new_tree});continue;}
  ck("actual."+n.path+".identity",r.sha===n.new_tree&&r.truncated===false);
  ck("actual."+n.path+".hash",G.treeHash(r.tree)===n.new_tree);
  ck("actual."+n.path+".complete_entries",eq(sort(r.tree),sort(n.entries)));
  newNodes[n.new_tree]=r.tree.map(norm);
 }
 const added=[],changed=[],deleted=[];
 function walk(a,b,path){
  if(a===b)return;
  const aa=a?(oldNodes[a]||[]):[],bb=newNodes[b];
  if(!bb)return;
  const am=new Map(aa.map(x=>[x.path,x])),bm=new Map(bb.map(x=>[x.path,x]));
  for(const e of aa)if(!bm.has(e.path))deleted.push(path?path+"/"+e.path:e.path);
  for(const e of bb){
   const p=path?path+"/"+e.path:e.path,o=am.get(e.path);
   if(!o){if(e.type==="tree")walk(null,e.sha,p);else added.push({path:p,mode:e.mode,type:e.type,sha:e.sha});}
   else if(eq(norm(o),norm(e))){ck("inherited."+p,true);}
   else if(o.type==="tree"&&e.type==="tree"&&o.mode===e.mode){ck("changed_directory."+p,!!byNew[e.sha]&&byNew[e.sha].old_tree===o.sha);walk(o.sha,e.sha,p);}
   else changed.push({path:p,old:o,current:e});
  }
 }
 if(!pending.length){
  walk(I.plan.parent.tree,I.candidate.tree,"");
  ck("delta.no_overwrites",changed.length===0);ck("delta.no_deletions",deleted.length===0);
  ck("delta.complete_addition_count",added.length===I.plan.additions.length);
  const expected=new Map(I.plan.additions.map(x=>[x.path,x]));
  for(const a of added){const e=expected.get(a.path);ck("leaf."+a.path,!!e&&a.mode===e.mode&&a.type===e.type&&a.sha===e.sha);expected.delete(a.path);}
  ck("delta.no_unlisted_missing",expected.size===0);
 }
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.additive-canonical-source-evidence.v1",status:failed.length?"FAIL":pending.length?"PENDING_CANONICAL_READBACK":"PASS_COMPLETE_ADDITIVE_CANONICAL_TREE",candidate:I.candidate,counts:{passed:checks.length-failed.length,failed:failed.length,pending_nodes:pending.length,canonical_nodes:I.plan.nodes.length,additions:added.length,overwrites:changed.length,deletions:deleted.length},pending,checks,actual_additions:added,qualification:"Every changed canonical node is reconstructed and hashed from complete ordinary Git metadata; unchanged subtrees are preserved by identity. No opaque body or ref access."};
})
