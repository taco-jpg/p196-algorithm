return function build245RepairMetadataDelta(H,Old,F){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const paths=["TARGET_SPECIFICATION.json","CURRENT_SOURCE_AUTHORITY.json","SOURCE_PEER_PUBLICATION_BINDING.json","QUERY_INVENTORY.json","CURRENT_PREPARATION_ACCOUNTING.json","ACTIVATION.TEMPLATE.json","ROOT_ACTIVATION_REQUIREMENTS.json","INPUT_BINDINGS.json","PREFREEZE_OBSERVATIONS.json","FROZEN245_PREACTIVATION_BINDINGS.json","PUBLICATION_PLAN.json"];
 function diff(a,b,path,ops,orders){
  if(eq(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){const n=Math.min(a.length,b.length);for(let k=0;k<n;k++)diff(a[k],b[k],path.concat(k),ops,orders);for(let k=a.length-1;k>=b.length;k--)ops.push({op:"remove",path:path.concat(k),before:a[k]});for(let k=a.length;k<b.length;k++)ops.push({op:"add",path:path.concat(k),after:b[k]});}
  else if(object(a)&&object(b)){const ak=Object.keys(a),bk=Object.keys(b);if(!eq(ak,bk))orders.push({path,before:ak,after:bk});for(const k of ak)if(!(k in b))ops.push({op:"remove",path:path.concat(k),before:a[k]});for(const k of bk)if(!(k in a))ops.push({op:"add",path:path.concat(k),after:b[k]});else diff(a[k],b[k],path.concat(k),ops,orders);}
  else ops.push({op:"replace",path,before:a,after:b});
 }
 function apply(value,ops,orders,reverse){
  let x=clone(value);for(const o of reverse?[...ops].reverse():ops){const kind=reverse?(o.op==="add"?"remove":o.op==="remove"?"add":"replace"):o.op,v=reverse?o.before:o.after;
   if(!o.path.length){x=clone(v);continue;}let q=x;for(const k of o.path.slice(0,-1))q=q[k];const k=o.path.at(-1);
   if(kind==="remove"){if(Array.isArray(q))q.splice(k,1);else delete q[k];}else if(kind==="add"&&Array.isArray(q))q.splice(k,0,clone(v));else q[k]=clone(v);
  }
  for(const g of orders){let q=x;for(const k of g.path)q=q[k];const order=reverse?g.before:g.after;if(!object(q)||!eq(Object.keys(q).sort(),[...order].sort()))throw Error("metadata order key mismatch");const z=Object.fromEntries(order.map(k=>[k,q[k]]));if(!g.path.length)x=z;else{let p=x;for(const k of g.path.slice(0,-1))p=p[k];p[g.path.at(-1)]=z;}}
  return x;
 }
 const documents=paths.map(path=>{
  const introduced=!(path in Old),a=introduced?null:JSON.parse(Old[path]),b=JSON.parse(F[path]),operations=[],object_order_groups=[];
  if(!introduced&&J(a)!==Old[path]||J(b)!==F[path])throw Error("noncanonical "+path);
  diff(a,b,[],operations,object_order_groups);
  const forward=J(apply(a,operations,object_order_groups,false))===F[path],z=apply(b,operations,object_order_groups,true),inverse=introduced?z===null:J(z)===Old[path];
  if(!forward||!inverse)throw Error("whole metadata inverse "+path);
  return{path,before:introduced?null:H.fingerprint(Old[path]),after:H.fingerprint(F[path]),introduced_document:introduced,basis:"frozen_never_entered245_preparation",operations,object_order_groups,whole_forward:forward,whole_inverse:inverse};
 });
 return{schema:"p196-native245r1-exact-current-metadata-delta-v1",document_count:documents.length,operation_count:documents.reduce((n,d)=>n+d.operations.length,0),order_group_count:documents.reduce((n,d)=>n+d.object_order_groups.length,0),documents,all_whole_forward:true,all_whole_inverse:true,frozen245_was_never_entered:true,no_historical_suite_rerun:true,native:0,provider:0,ref:0};
};
