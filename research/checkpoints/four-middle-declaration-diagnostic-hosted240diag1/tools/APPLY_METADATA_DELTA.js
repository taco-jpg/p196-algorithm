function applyDiagnosticMetadataDelta(raw,group,direction){
 let value=JSON.parse(raw);
 const inverse=direction==="inverse";
 const ops=inverse?[...group.operations].reverse():group.operations;
 function parent(path){if(!path.length)return[null,null];let q=value;for(const k of path.slice(0,-1))q=q[k];return[q,path[path.length-1]];}
 for(const op of ops){
  let kind=op.op,before=op.before,after=op.after;
  if(inverse){kind=kind==="add"?"remove":kind==="remove"?"add":"replace";before=op.after;after=op.before;}
  const [p,k]=parent(op.path);
  if(kind!=="add"){
   const observed=p===null?value:p[k];
   if(JSON.stringify(observed)!==JSON.stringify(before))throw Error("Metadata operation preimage differs");
  }
  if(p===null){if(kind!=="replace")throw Error("Unsupported root add/remove");value=after;}
  else if(kind==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
  else if(kind==="add"){if(Array.isArray(p))p.splice(k,0,after);else p[k]=after;}
  else p[k]=after;
 }
 for(const order of [...group.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){
  const [p,k]=parent(order.path),obj=p===null?value:p[k],keys=inverse?order.before:order.after;
  if(Object.keys(obj).length!==keys.length||keys.some(key=>!Object.prototype.hasOwnProperty.call(obj,key)))throw Error("Metadata object-key set differs");
  const sorted={};for(const key of keys)sorted[key]=obj[key];
  if(p===null)value=sorted;else p[k]=sorted;
 }
 return JSON.stringify(value,null,2)+"\n";
}
