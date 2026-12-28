return function(I,U){
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",leaf=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const sort=es=>es.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),pairs=new Map();
 if(new Set(I.operations.map(o=>o.path)).size!==I.operations.length)throw Error("operation collision");
 for(const b of I.base_nodes.slice().sort((a,b)=>depth(b.path)-depth(a.path)||b.path.length-a.path.length)){
  if(b.sha===null?b.entries.length!==0:U.treeHash(b.entries)!==b.sha)throw Error("base tree");
  const es=new Map(b.entries.map(e=>[e.path,{...e}]));
  for(const o of I.operations.filter(o=>parent(o.path)===b.path)){
   const e=es.get(leaf(o.path));
   const norm=t=>t?{mode:t.mode,type:t.type,sha:t.sha??t.git_blob,size:t.size??t.bytes}:null;
   if(!U.eq(norm(e),norm(o.before)))throw Error("operation preimage "+o.path);
   es.set(leaf(o.path),{path:leaf(o.path),mode:o.after.mode,type:"blob",sha:o.after.git_blob,size:o.after.bytes});
  }
  for(const ch of I.base_nodes.filter(n=>n.path!==""&&parent(n.path)===b.path)){
   const q=pairs.get(ch.path);if(!q)throw Error("missing completed child");
   es.set(leaf(ch.path),{path:leaf(ch.path),mode:"040000",type:"tree",sha:q.after_sha,size:null});
  }
  const after=sort([...es.values()]);
  pairs.set(b.path,{path:b.path,before_sha:b.sha,after_sha:U.treeHash(after),before_entries:sort(b.entries),after_entries:after});
 }
 const boundaries=[],diffs=[];
 for(const p of pairs.values()){
  const b=new Map(p.before_entries.map(e=>[e.path,e])),a=new Map(p.after_entries.map(e=>[e.path,e]));
  for(const n of new Set([...b.keys(),...a.keys()])){
   const be=b.get(n),ae=a.get(n),path=p.path?p.path+"/"+n:n;
   if(U.eq(U.norm(be),U.norm(ae)))boundaries.push({path,entry:U.norm(ae)});
   else if(be?.type!=="tree"&&ae?.type!=="tree")diffs.push({path,before:U.norm(be),after:U.norm(ae)});
   else if(!pairs.has(path))throw Error("unclosed directory change");
  }
 }
 if(diffs.length!==I.operations.length)throw Error("leaf count");
 for(const d of diffs){const o=I.operations.find(o=>o.path===d.path);if(!o||!U.eq(d.after,{mode:o.after.mode,type:"blob",sha:o.after.git_blob,size:o.after.bytes}))throw Error("leaf mismatch");}
 const inverse_ops=I.operations.slice().reverse().map(o=>({path:o.path,operation:o.before?"MODIFY":"DELETE",before:o.after,after:o.before}));
 const restored=new Map(),inverse_nodes=[];
 for(const p of [...pairs.values()].sort((a,b)=>depth(b.path)-depth(a.path)||b.path.length-a.path.length)){
  const es=new Map(p.after_entries.map(e=>[e.path,{...e}]));
  for(const o of inverse_ops.filter(o=>parent(o.path)===p.path)){if(o.after)es.set(leaf(o.path),{path:leaf(o.path),mode:o.after.mode,type:"blob",sha:o.after.git_blob,size:o.after.bytes});else es.delete(leaf(o.path));}
  for(const ch of [...pairs.values()].filter(q=>q.path!==""&&parent(q.path)===p.path)){const r=restored.get(ch.path);if(!r)throw Error("missing inverse child");if(r.sha===null)es.delete(leaf(ch.path));else es.set(leaf(ch.path),{path:leaf(ch.path),mode:"040000",type:"tree",sha:r.sha,size:null});}
  const entries=sort([...es.values()]);
  if(!U.eq(entries,p.before_entries))throw Error("inverse entries "+p.path);
  const sha=p.before_sha===null?(entries.length?undefined:null):U.treeHash(entries);
  if(sha!==p.before_sha)throw Error("inverse hash "+p.path);
  const r={path:p.path,sha,entries};restored.set(p.path,r);inverse_nodes.push(r);
 }
 return {complete_raw_node_pairs:sort([...pairs.values()]),unchanged_boundaries:sort(boundaries),inverse_operations:inverse_ops,inverse_raw_nodes:sort(inverse_nodes),computed_prospective_tree:pairs.get("").after_sha,inverse_restores:restored.get("").sha,actual_leaf_diff:sort(diffs)};
};