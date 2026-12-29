function buildQ14Native03Tree(I,G){
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"&&Number.isInteger(e.size)?{size:e.size}:{})});
 const rows=I.entries.map(e=>({...e})),nodes=[],seen=new Set();
 for(const e of rows){if(seen.has(e.path)||e.path.startsWith("/")||e.path.split("/").some(p=>!p||p==="."||p===".."))throw Error("invalid or duplicate path "+e.path);seen.add(e.path);if(!/^[0-9a-f]{40}$/.test(e.sha))throw Error("invalid SHA");}
 function build(path,base,rs){
  let before=[];
  if(base){const n=I.parent_nodes[base];if(!n||n.truncated||G.treeHash(n.tree)!==base)throw Error("missing complete canonical parent "+path);before=n.tree.map(clean);}
  const current=new Map(before.map(e=>[e.path,{...e}])),groups=new Map(),added=[];
  for(const r of rs){const parts=r.path.slice(path?path.length+1:0).split("/");const name=parts.shift();if(!groups.has(name))groups.set(name,[]);groups.get(name).push(r);}
  for(const [name,group] of groups){
   const full=path?path+"/"+name:name,exact=group.find(r=>r.path===full),old=current.get(name);
   if(exact){if(group.length!==1)throw Error("leaf/subtree overlap "+full);if(old)throw Error("overwrite forbidden "+full);current.set(name,clean({...exact,path:name}));added.push(full);}
   else{if(old&&old.type!=="tree")throw Error("non-tree ancestor "+full);const child=build(full,old?old.sha:null,group);current.set(name,{path:name,mode:"040000",type:"tree",sha:child});}
  }
  const entries=[...current.values()].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
  const sha=G.treeHash(entries);nodes.push({path,sha,base_sha:base,before_entries:before,entries,direct_additions:added});
  return sha;
 }
 const tree=build("",I.fixed_parent.tree,rows);
 return{schema:"p196.q14-native03.complete-additive-tree-plan.v1",fixed_parent:I.fixed_parent,predicted_tree:tree,entries:rows,nodes,changed_node_count:nodes.length,blob_additions:rows.filter(e=>e.type==="blob").length,graft_additions:rows.filter(e=>e.type==="tree").length,overwrite:0,deletion:0,refs:0,runtime:0};
}
