return function(O,raw,proofs,commit,U){
 const checks=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Object.assign(new Error(name),{checks});};
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",leaf=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const norm=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.type==="tree"?null:e.size??e.bytes}:null;
 const sorted=x=>x.map(norm).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const nodes=new Map(raw.map(t=>[t.sha,t])),byPath=new Map(proofs.map(p=>[p.path,p])),pairs=new Map(O.complete_raw_node_pairs.map(p=>[p.path,p]));
 ck("commit/exact-tree",commit.tree.sha===O.computed_prospective_tree);
 ck("commit/exact-parents",U.eq(commit.parents.map(p=>p.sha),O.required_ordered_parents));
 for(const p of O.complete_raw_node_pairs){const actual=nodes.get(p.after_sha);ck("raw/"+p.path+"/actual",!!actual);ck("raw/"+p.path+"/complete-entries",U.eq(sorted(actual.entries),sorted(p.after_entries)));ck("raw/"+p.path+"/Git",U.treeHash(actual.entries)===p.after_sha);}
 for(const proof of proofs){let sha=O.computed_prospective_tree;for(const c of proof.chain){const n=nodes.get(sha);ck("path/"+proof.path+"/"+c.directory+"/rooted",!!n&&c.tree===sha);const e=n.entries.find(e=>e.path===c.entry.path);ck("path/"+proof.path+"/"+c.directory+"/typed-entry",U.eq(norm(e),norm(c.entry)));sha=c.entry.sha;}ck("path/"+proof.path+"/leaf",sha===proof.entry.sha);}
 for(const op of O.operations){const e=byPath.get(op.path).entry;ck("operation/"+op.path,U.eq(norm(e),norm({path:leaf(op.path),...op.after})));}
 for(const b of O.unchanged_boundaries){const e=byPath.get(b.path).entry;ck("boundary/"+b.path,U.eq(norm(e),norm({path:leaf(b.path),...b.entry})));}
 for(const r of O.exact_existing_reuses){const e=byPath.get(r.canonical_path).entry;ck("reuse/"+r.canonical_path,U.eq(norm(e),norm({path:leaf(r.canonical_path),mode:r.mode,type:"blob",...r.identity})));}
 const restored=new Map();
 for(const p of [...pairs.values()].sort((a,b)=>depth(b.path)-depth(a.path)||b.path.length-a.path.length)){
  const entries=new Map(nodes.get(p.after_sha).entries.map(e=>[e.path,{...e}]));
  for(const op of O.inverse_operations.filter(o=>parent(o.path)===p.path)){ck("inverse/"+op.path+"/preimage",U.eq(norm(entries.get(leaf(op.path))),norm({path:leaf(op.path),...op.before})));if(op.after)entries.set(leaf(op.path),{path:leaf(op.path),mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes});else entries.delete(leaf(op.path));}
  for(const child of [...pairs.values()].filter(c=>c.path&&parent(c.path)===p.path)){const r=restored.get(child.path);ck("inverse/"+child.path+"/child",!!r);if(r.sha===null)entries.delete(leaf(child.path));else entries.set(leaf(child.path),{path:leaf(child.path),mode:"040000",type:"tree",sha:r.sha});}
  const es=sorted([...entries.values()]);ck("inverse/"+p.path+"/complete",U.eq(es,sorted(p.before_entries)));
  const sha=p.before_sha===null?(es.length?undefined:null):U.treeHash(es);ck("inverse/"+p.path+"/Git",sha===p.before_sha);restored.set(p.path,{sha,entries:es});
 }
 ck("inverse/restores75cf",restored.get("").sha===O.canonical_base.tree);
 const root=pairs.get(""),actual=nodes.get(O.computed_prospective_tree).entries;
 for(const e of root.before_entries.filter(e=>e.path!=="research"))ck("nonresearch/"+e.path,U.eq(norm(actual.find(x=>x.path===e.path)),norm(e)));
 ck("scope/exact302-59-6",O.operations.length===302&&O.unchanged_boundaries.length===59&&O.exact_existing_reuses.length===6&&proofs.length===367);
 return {status:"PASS",checks,count:checks.length,actual_tree:O.computed_prospective_tree,actual_commit:commit.sha,inverse:restored.get("").sha,paths:proofs.length,changed_directories:pairs.size,fresh_raw_directories:nodes.size};
};