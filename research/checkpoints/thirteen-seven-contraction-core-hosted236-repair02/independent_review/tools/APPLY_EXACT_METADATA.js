function applyMetadata(raw,doc,inverse){
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
return (function applyMetadata(raw,doc,inverse){
 let v=JSON.parse(raw);const before=inverse?"after":"before",after=inverse?"before":"after";
 for(const op of inverse?[...doc.operations].reverse():doc.operations){
  let parent=v;for(const k of op.path.slice(0,-1))parent=parent[k];
  if(op.path.length===0){if(!eq(v,op[before]))throw Error("root preimage");v=op[after];continue;}
  const k=op.path.at(-1),present=Object.hasOwn(parent,k);
  if(present!==op[before+"_present"]||(present&&!eq(parent[k],op[before])))throw Error("metadata preimage "+op.path.join("."));
  if(op[after+"_present"])parent[k]=op[after];else delete parent[k];
 }
 for(const order of [...doc.key_order_groups].sort((a,b)=>b.path.length-a.path.length)){
  let item=v;for(const k of order.path)item=item[k];const keys=order[inverse?"before_keys":"after_keys"];
  if(!eq([...Object.keys(item)].sort(),[...keys].sort()))throw Error("metadata key order set");
  const ordered=Object.fromEntries(keys.map(k=>[k,item[k]]));
  if(order.path.length===0)v=ordered;else{let p=v;for(const k of order.path.slice(0,-1))p=p[k];p[order.path.at(-1)]=ordered;}
 }
 return JSON.stringify(v,null,2)+"\n";
}
)(raw,doc,inverse);
}
