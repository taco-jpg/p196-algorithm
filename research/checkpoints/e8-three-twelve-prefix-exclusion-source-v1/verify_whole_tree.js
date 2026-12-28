function verifyWhole(input,H,G) {
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(check,ok,detail)=>{if(!ok)throw Error(check);checks.push({check,result:"PASS",detail});};
 const strip=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const sorted=e=>e.map(strip).sort((a,b)=>a.path.localeCompare(b.path));
 const c=input.candidate_metadata;
 ck("candidate-commit",c.sha===input.candidate&&c.tree.sha===input.tree&&c.parents.length===1&&c.parents[0].sha===input.parent.commit,{candidate:c.sha,tree:c.tree.sha,parents:c.parents.map(x=>x.sha)});
 const seen=new Set(),leafSet=new Set(input.files.map(x=>x.path));
 ck("unique-leaf-additions",leafSet.size===input.files.length,input.files.length);
 const byPath=Object.fromEntries(input.nodes.map(n=>[n.path,n])),fresh=Object.fromEntries(input.fresh_nodes.map(n=>[n.path,n.tree]));
 for(const n of input.nodes){
  ck("unique-canonical-path:"+n.path,!seen.has(n.path),n.path);seen.add(n.path);
  ck("complete-parent-node:"+n.path,n.before_sha===null?n.before_entries.length===0:G.treeHash(n.before_entries)===n.before_sha,n.before_sha);
  const f=fresh[n.path];
  ck("fresh-complete-node:"+n.path,!!f&&!f.truncated&&f.sha===n.after_sha&&G.treeHash(f.tree)===n.after_sha,n.after_sha);
  ck("all-new-entries-exact:"+n.path,eq(sorted(f.tree),sorted(n.after_entries)),{entries:f.tree.length});
  const before=Object.fromEntries(n.before_entries.map(x=>[x.path,x])),after=Object.fromEntries(f.tree.map(x=>[x.path,x])),changed=new Set(n.changed_names);
  ck("all-inherited-siblings-exact:"+n.path,Object.keys(before).filter(k=>!changed.has(k)).every(k=>eq(strip(before[k]),strip(after[k]))),{inherited:Object.keys(before).filter(k=>!changed.has(k)).length});
  ck("no-unlisted-child-change:"+n.path,Object.keys(after).filter(k=>!changed.has(k)).every(k=>before[k]&&eq(strip(before[k]),strip(after[k]))),{changed_names:n.changed_names});
  ck("no-deletion:"+n.path,Object.keys(before).every(k=>after[k]),0);
  for(const name of n.changed_names){
   const full=n.path?n.path+"/"+name:name,a=after[name],b=before[name];
   if(a.type==="blob"){
    ck("declared-new-leaf:"+full,!b&&leafSet.has(full),a.sha);
   }else ck("exact-child-link:"+full,a.type==="tree"&&!!byPath[full]&&byPath[full].after_sha===a.sha&&(!b||b.type==="tree"&&byPath[full].before_sha===b.sha),a.sha);
  }
 }
 for(const f of input.files){
  const pieces=f.path.split("/"),name=pieces.pop(),p=pieces.join("/"),e=fresh[p]?.tree.find(x=>x.path===name);
  ck("physical-leaf:"+f.path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===f.pin.git_blob,f.pin);
 }
 ck("root-before-after",byPath[""].before_sha===input.parent.tree&&byPath[""].after_sha===input.tree,{before:input.parent.tree,after:input.tree});
 return {schema:"p196.e8.three-twelve-prefix.whole-tree-checks.v1",status:"PASS_COMPLETE_ADDITIVE_TREE_SOURCE_ONLY",check_count:checks.length,checks,files:input.files.length,complete_nodes:input.nodes.length,overwrites:0,deletions:0,unlisted_changes:0};
}
