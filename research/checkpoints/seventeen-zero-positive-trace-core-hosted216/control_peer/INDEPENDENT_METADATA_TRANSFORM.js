function transform(raw,recipe,reverse){
 let tree=JSON.parse(raw);
 const operations=reverse?[...recipe.operations].reverse():recipe.operations;
 for(const original of operations){
  const op=reverse?{kind:original.kind==="add"?"remove":original.kind==="remove"?"add":"replace",path:original.path,before:original.after,after:original.before}:original;
  let node=tree;for(const key of op.path.slice(0,-1))node=node[key];
  const key=op.path.at(-1);
  if(op.kind==="add"){if(Object.hasOwn(node,key))throw Error("Existing added key "+op.path.join("."));}
  else if(!Object.hasOwn(node,key)||H.canon(node[key])!==H.canon(op.before))throw Error("Wrong metadata preimage "+op.path.join("."));
  if(op.kind==="remove"){if(Array.isArray(node))node.splice(Number(key),1);else delete node[key];}
  else if(Array.isArray(node)&&op.kind==="add")node.splice(Number(key),0,clone(op.after));else node[key]=clone(op.after);
 }
 for(const order of recipe.key_orders??[]){
  const path=order.path,keys=reverse?order.before:order.after;
  let node=tree;for(const key of path)node=node[key];
  if(!node||Array.isArray(node)||H.canon(Object.keys(node).sort())!==H.canon([...keys].sort()))throw Error("Key-order domain "+path.join("."));
  const reordered=Object.fromEntries(keys.map(key=>[key,node[key]]));
  if(path.length===0)tree=reordered;
  else{let parent=tree;for(const key of path.slice(0,-1))parent=parent[key];parent[path.at(-1)]=reordered;}
 }
 return fmt(tree);
}
