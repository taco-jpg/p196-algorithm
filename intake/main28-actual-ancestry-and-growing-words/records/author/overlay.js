return function(I,T) {
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",leaf=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const tuple=t=>t?{mode:t.mode,type:t.type??"blob",sha:t.sha??t.git_blob,size:t.size??t.bytes??null}:null;
 const entry=e=>({path:e.path,...tuple(e)}),sort=a=>a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(b,m)=>{if(!b)throw Error(m);},nodes=new Map(I.base_nodes.map(n=>[n.path,{path:n.path,sha:n.sha,entries:sort(n.entries.map(entry))}])),pairs=new Map();
 need(nodes.size===I.base_nodes.length,"duplicate base path");need(new Set(I.operations.map(o=>o.path)).size===I.operations.length,"operation collision");
 const required=new Set([""]);for(const o of I.operations){let p=parent(o.path);for(;;){required.add(p);if(!p)break;p=parent(p);}}
 need(required.size===nodes.size&&[...required].every(p=>nodes.has(p)),"exact affected-directory domain");
 for(const n of nodes.values()){
  need(n.sha===null?n.entries.length===0:T.tree(n.entries).sha===n.sha,"base raw identity "+n.path);
  if(n.path){const pn=nodes.get(parent(n.path)),pe=pn?.entries.find(e=>e.path===leaf(n.path));need(n.sha===null?!pe:pe?.type==="tree"&&pe.sha===n.sha,"base parent closure "+n.path);}
 }
 for(const n of [...nodes.values()].sort((a,b)=>depth(b.path)-depth(a.path)||b.path.length-a.path.length)){
  const es=new Map(n.entries.map(e=>[e.path,{...e}]));
  for(const o of I.operations.filter(o=>parent(o.path)===n.path)){
   need(eq(tuple(es.get(leaf(o.path))),tuple(o.before)),"operation preimage "+o.path);
   if(o.after)es.set(leaf(o.path),{path:leaf(o.path),...tuple(o.after)});else es.delete(leaf(o.path));
  }
  for(const ch of [...nodes.values()].filter(x=>x.path&&parent(x.path)===n.path)){
   const q=pairs.get(ch.path);need(q,"completed child");es.set(leaf(ch.path),{path:leaf(ch.path),mode:"040000",type:"tree",sha:q.after_sha,size:null});
  }
  const after=sort([...es.values()]);pairs.set(n.path,{path:n.path,before_sha:n.sha,after_sha:T.tree(after).sha,before_entries:n.entries,after_entries:after});
 }
 const boundaries=[],diffs=[];
 for(const p of pairs.values()){
  const before=new Map(p.before_entries.map(e=>[e.path,e])),after=new Map(p.after_entries.map(e=>[e.path,e]));
  for(const name of new Set([...before.keys(),...after.keys()])){
   const b=before.get(name),a=after.get(name),path=p.path?p.path+"/"+name:name;
   if(eq(tuple(b),tuple(a)))boundaries.push({path,entry:tuple(a)});
   else if(b?.type!=="tree"&&a?.type!=="tree")diffs.push({path,before:tuple(b),after:tuple(a)});
   else need(pairs.has(path),"unclosed directory delta "+path);
  }
 }
 need(diffs.length===I.operations.length,"exact leaf cardinality");
 for(const d of diffs){const o=I.operations.find(x=>x.path===d.path);need(o&&eq(d.before,tuple(o.before))&&eq(d.after,tuple(o.after)),"exact typed operation "+d.path);}
 const inverse=I.operations.slice().reverse().map(o=>({path:o.path,operation:o.before?(o.after?"MODIFY":"ADD"):"DELETE",before:o.after,after:o.before})),restored=new Map();
 for(const p of [...pairs.values()].sort((a,b)=>depth(b.path)-depth(a.path)||b.path.length-a.path.length)){
  const es=new Map(p.after_entries.map(e=>[e.path,{...e}]));
  for(const o of inverse.filter(x=>parent(x.path)===p.path)){need(eq(tuple(es.get(leaf(o.path))),tuple(o.before)),"inverse operation preimage");if(o.after)es.set(leaf(o.path),{path:leaf(o.path),...tuple(o.after)});else es.delete(leaf(o.path));}
  for(const ch of [...pairs.values()].filter(x=>x.path&&parent(x.path)===p.path)){const r=restored.get(ch.path);need(r,"inverse child");if(r.sha===null)es.delete(leaf(ch.path));else es.set(leaf(ch.path),{path:leaf(ch.path),mode:"040000",type:"tree",sha:r.sha,size:null});}
  const entries=sort([...es.values()]);need(eq(entries,p.before_entries),"inverse complete entries "+p.path);
  const sha=p.before_sha===null?(entries.length?undefined:null):T.tree(entries).sha;need(sha===p.before_sha,"inverse raw identity "+p.path);restored.set(p.path,{path:p.path,sha,entries});
 }
 return{schema:"finite-complete-raw-overlay-v1",computed_tree:pairs.get("").after_sha,inverse_restores:restored.get("").sha,operations:I.operations,complete_raw_node_pairs:sort([...pairs.values()]),unchanged_boundaries:sort(boundaries),typed_leaf_diff:sort(diffs),inverse_operations:inverse,inverse_raw_nodes:sort([...restored.values()]),counts:{operations:I.operations.length,add:I.operations.filter(o=>!o.before&&o.after).length,modify:I.operations.filter(o=>o.before&&o.after).length,delete:I.operations.filter(o=>o.before&&!o.after).length,raw_directories:pairs.size,unchanged_boundaries:boundaries.length},actual_commit:null,actual_tree:null};
};