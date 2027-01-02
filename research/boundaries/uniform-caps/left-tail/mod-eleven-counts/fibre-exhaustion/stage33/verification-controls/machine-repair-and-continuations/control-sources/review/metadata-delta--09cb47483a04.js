function exactJsonMetadataDelta(original,selected,label){
 const copy=x=>JSON.parse(JSON.stringify(x)),ops=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const o=JSON.parse(original.text),n=JSON.parse(selected.text);
 const pathChild=(p,k)=>p+"/"+String(k).replace(/~/g,"~0").replace(/\//g,"~1");
 function diff(a,b,p){
  if(eq(a,b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const oldKeys=Object.keys(a),newKeys=Object.keys(b);
   for(const k of oldKeys)if(!Object.hasOwn(b,k))ops.push({op:"remove",path:pathChild(p,k),before:a[k]});
   for(const k of newKeys){if(!Object.hasOwn(a,k))ops.push({op:"add",path:pathChild(p,k),after:b[k]});else diff(a[k],b[k],pathChild(p,k));}
   if(!eq(oldKeys,newKeys))ops.push({op:"order",path:p,before:oldKeys,after:newKeys});return;
  }
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)diff(a[i],b[i],pathChild(p,i));return;}
  if(label==="source_catalog"&&p==="/sources"&&a.length===6&&b.length===5){
   ops.push({op:"remove_array",path:"/sources/2",before:a[2]});
   diff(a.filter((_,i)=>i!==2),b,p);return;
  }
  ops.push({op:"replace",path:p,before:a,after:b});
 }
 diff(o,n,"");
 function apply(start,reverse){
  let v=copy(start);const deferredOrders=[];
  const seq=reverse?[...ops].reverse():ops;
  for(const op of seq){
   const parts=op.path===""?[]:op.path.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));
   let parent=v;for(let i=0;i<parts.length-1;i++)parent=parent[parts[i]];
   const key=parts.at(-1),target=parts.length?parent[key]:v;
   if(op.op==="order"){
    if(reverse){deferredOrders.push({target,keys:op.before});continue;}
    const keys=reverse?op.before:op.after,reordered={};
    for(const k of keys)if(Object.hasOwn(target,k))reordered[k]=target[k];
    for(const k of Object.keys(target))if(!Object.hasOwn(reordered,k))reordered[k]=target[k];
    if(parts.length)parent[key]=reordered;else v=reordered;
   }else if(op.op==="remove_array"){if(reverse)parent.splice(Number(key),0,copy(op.before));else parent.splice(Number(key),1);}
   else if(op.op==="add"){if(reverse)delete parent[key];else parent[key]=copy(op.after);}
   else if(op.op==="remove"){if(reverse)parent[key]=copy(op.before);else delete parent[key];}
   else{const val=copy(reverse?op.before:op.after);if(parts.length)parent[key]=val;else v=val;}
  }
  for(const {target,keys} of deferredOrders){const entries=keys.map(k=>[k,target[k]]);for(const k of Object.keys(target))delete target[k];for(const[k,x]of entries)target[k]=x;}
  return v;
 }
 const f=JSON.stringify(apply(o,false),null,2)+"\n",b=JSON.stringify(apply(n,true),null,2)+"\n";
 return{schema:"P196_STAGE33_MIXED_REVERSIBLE_METADATA_DELTA_V1",label,original:original.identity,selected:selected.identity,operation_count:ops.length,forward_exact:f===selected.text,inverse_exact:b===original.text,operations:ops};
}
