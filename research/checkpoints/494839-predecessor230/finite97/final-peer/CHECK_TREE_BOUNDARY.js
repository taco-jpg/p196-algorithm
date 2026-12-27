function checkTreeBoundary(B,H,T) {
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),roots={};
 for(const label of ["stage","candidate","ready"]){const p=B.plans[label],own=T.owned(p.owned_files),anc=T.ancestors(p);roots[label]=anc[""].sha;
  add(label+":leaf-count",Object.keys(p.owned_files).length===p.owned_leaf_count);add(label+":owned-root",own[""].sha===p.owned_tree);add(label+":owned-tree-count",Object.keys(own).length===p.owned_tree_records.length);
  for(const t of p.owned_tree_records){const got=own[t.path];add(label+":owned-hash:"+t.path,got.sha===t.sha&&got.bytes===t.bytes);add(label+":owned-entries:"+t.path,eq(got.tree,T.canon(t.tree)));if(label!=="ready"){const actual=B.evidence.trees[t.sha];add(label+":actual-owned:"+t.path,actual?.sha===t.sha&&actual.truncated===false&&eq(T.canon(actual.tree),got.tree));}}
  for(const a of p.ancestor_boundaries){const actual=B.evidence.trees[a.before.sha],before=T.hash(a.before.tree),after=anc[a.path];add(label+":before:"+a.path,actual?.sha===a.before.sha&&actual.truncated===false&&eq(T.canon(actual.tree),T.canon(a.before.tree)));add(label+":before-hash:"+a.path,before.sha===a.before.sha&&before.bytes===a.before.bytes);add(label+":after-hash-and-siblings:"+a.path,after.sha===a.after.sha&&after.bytes===a.after.bytes&&eq(after.tree,T.canon(a.after.tree)));if(label!=="ready"){const got=B.evidence.trees[a.after.sha];add(label+":actual-after:"+a.path,got?.sha===a.after.sha&&got.truncated===false&&eq(T.canon(got.tree),after.tree));}}
  add(label+":root",roots[label]===p.expected_root);
  if(label!=="ready")for(const [path,pin] of Object.entries(p.owned_files)){const e=T.lookup(B.evidence.trees,p.expected_root,p.owned_prefix+"/"+path);add(label+":leaf:"+path,e?.sha===pin.git_blob&&e.mode==="100644"&&e.type==="blob");add(label+":size:"+path,e?.size===pin.bytes);}
 }
 const h=B.handoff;
 add("all-three-root-identities",roots.stage===h.stage_tree&&roots.candidate===h.candidate_tree&&roots.ready===h.expected_ready_tree);
 for(const [n,sha,tree,parent] of [["stage",h.stage_commit,h.stage_tree,h.base_commit],["candidate",h.candidate,h.candidate_tree,h.stage_commit]]){const c=B.evidence.commits[n];add(n+":commit-sole-parent",c.sha===sha&&c.tree.sha===tree&&c.parents.length===1&&c.parents[0].sha===parent);}
 add("base-commit",B.evidence.commits.base.sha===h.base_commit&&B.evidence.commits.base.tree.sha===h.base_tree);
 function delta(a,b){return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().filter(k=>!a[k]||!b[k]||!eq(a[k],b[k])).map(k=>({path:k,status:!a[k]?"added":!b[k]?"removed":"modified",sha:b[k]?.git_blob}));}
 for(const n of ["stage","candidate"]){const p=B.plans[n],d=delta(n==="stage"?{}:B.plans.stage.owned_files,p.owned_files);const expected=d.map(r=>({...r,path:p.owned_prefix+"/"+r.path})).concat([{path:h.workflow,status:n==="stage"?"added":"modified",sha:(p.actual_workflow.after??p.actual_workflow.pin).git_blob}]).sort((a,b)=>a.path.localeCompare(b.path));
  const c=B.evidence.comparisons[n],observed=c.files.map(r=>({path:r.filename,status:r.status,sha:r.sha})).sort((a,b)=>a.path.localeCompare(b.path));add(n+":compare-complete",c.too_large!==true&&c.total_commits===1&&c.ahead_by===1&&c.behind_by===0&&eq(expected,observed));
  add(n+":elements",eq(p.tree_elements.map(r=>({path:r.path,status:expected.find(e=>e.path===r.path)?.status,sha:r.sha})).sort((a,b)=>a.path.localeCompare(b.path)),expected));
  add(n+":exact-delta-counts",n==="stage"?d.length===128&&d.every(x=>x.status==="added"):d.length===6&&d.filter(x=>x.status==="added").length===5&&d.filter(x=>x.status==="modified").length===1&&d.find(x=>x.status==="modified")?.path==="gate/INPUTS.json");
 }
 const readyDelta=delta(B.plans.candidate.owned_files,B.plans.ready.owned_files);
 add("ready-only-inputs",readyDelta.length===1&&readyDelta[0].path==="gate/INPUTS.json"&&readyDelta[0].sha===h.ready_inputs.git_blob);
 add("ready-two-paths",B.plans.ready.tree_elements.length===2&&B.plans.ready.tree_elements.every(e=>(e.path===h.owned_prefix+"/gate/INPUTS.json"&&e.sha===h.ready_inputs.git_blob)||(e.path===h.workflow&&e.sha===h.ready_workflow.git_blob)));
 add("base-owned-absent",T.lookup(B.evidence.trees,h.base_tree,h.owned_prefix)===null);add("base-workflow-absent",T.lookup(B.evidence.trees,h.base_tree,h.workflow)===null);
 return {checks,roots};
}
