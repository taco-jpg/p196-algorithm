function exactMetadataDelta(beforeRaw,afterRaw,describe){
 const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw),enc=x=>JSON.stringify(x,null,2)+"\n";
 if(enc(before)!==beforeRaw||enc(after)!==afterRaw)throw Error("Exact pretty-2 LF canonical metadata required");
 const operations=[],keyOrders=[],esc=s=>s.replaceAll("~","~0").replaceAll("/","~1");
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,p){
  if(same(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)walk(a[i],b[i],p+"/"+i);return;}
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b);if(!same(ak,bk))keyOrders.push({pointer:p,before:ak,after:bk});
   for(const k of ak)if(!Object.hasOwn(b,k))operations.push({kind:"remove",pointer:p+"/"+esc(k),before:a[k]});
   for(const k of bk){if(!Object.hasOwn(a,k))operations.push({kind:"add",pointer:p+"/"+esc(k),after:b[k]});else walk(a[k],b[k],p+"/"+esc(k));}
   return;
  }
  operations.push({kind:"replace",pointer:p,before:a,after:b});
 }
 walk(before,after,"");
 function apply(value,inverse){
  value=JSON.parse(JSON.stringify(value));
  const parts=p=>p===""?[]:p.slice(1).split("/").map(x=>x.replaceAll("~1","/").replaceAll("~0","~"));
  function set(p,v,remove){const ps=parts(p);if(!ps.length){if(remove)throw Error("Remove root");value=v;return;}let at=value;for(const q of ps.slice(0,-1))at=at[q];if(remove)delete at[ps.at(-1)];else at[ps.at(-1)]=JSON.parse(JSON.stringify(v));}
  for(const op of inverse?[...operations].reverse():operations){const kind=inverse?({add:"remove",remove:"add",replace:"replace"}[op.kind]):op.kind;set(op.pointer,inverse?op.before:op.after,kind==="remove");}
  for(const order of [...keyOrders].sort((a,b)=>b.pointer.length-a.pointer.length)){
   const ps=parts(order.pointer);let at=value;for(const q of ps)at=at[q];const keys=inverse?order.before:order.after,obj={};
   if(Object.keys(at).length!==keys.length)throw Error("Key-order cardinality");
   for(const k of keys){if(!Object.hasOwn(at,k))throw Error("Missing ordered key");obj[k]=at[k];}set(order.pointer,obj,false);
  }
  return value;
 }
 if(enc(apply(before,false))!==afterRaw||enc(apply(after,true))!==beforeRaw)throw Error("Metadata forward/inverse mismatch");
 return{before:describe(beforeRaw),after:describe(afterRaw),operations,key_orders:keyOrders,forward_exact:true,inverse_exact:true};
}