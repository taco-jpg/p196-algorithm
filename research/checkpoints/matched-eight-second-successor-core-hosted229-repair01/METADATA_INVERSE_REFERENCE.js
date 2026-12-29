function exactJsonDelta(beforeRaw,afterRaw,H){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw),ops=[],orders=[];
 function walk(a,b,path){
  if(same(a,b))return;
  if(obj(a)&&obj(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   if(!same(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak)if(!Object.prototype.hasOwnProperty.call(b,k))ops.push({kind:"remove",path:[...path,k],before:a[k]});
   for(const k of bk)if(!Object.prototype.hasOwnProperty.call(a,k))ops.push({kind:"add",path:[...path,k],after:b[k]});else walk(a[k],b[k],[...path,k]);
  }else if(Array.isArray(a)&&Array.isArray(b)&&b.length>a.length&&a.every((v,i)=>same(v,b[i]))){
   ops.push({kind:"append",path,before_length:a.length,after_length:b.length,after:b.slice(a.length)});
  }else ops.push({kind:"replace",path,before:a,after:b});
 }
 walk(before,after,[]);
 const d={before:H.fingerprint(beforeRaw),after:H.fingerprint(afterRaw),operations:ops,key_orders:orders};
 if(applyJsonDelta(beforeRaw,d,false)!==afterRaw||applyJsonDelta(afterRaw,d,true)!==beforeRaw)throw Error("Exact JSON whole forward/inverse");
 return d;
}
function applyJsonDelta(raw,d,reverse){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let root=JSON.parse(raw);
 function get(path){let x=root;for(const k of path)x=x[k];return x;}
 function set(path,value){if(!path.length){root=value;return;}get(path.slice(0,-1))[path[path.length-1]]=value;}
 for(const o of reverse?[...d.operations].reverse():d.operations){
  const x=get(o.path);
  if(o.kind==="replace"){const old=reverse?o.after:o.before,next=reverse?o.before:o.after;if(!same(x,old))throw Error("JSON replace preimage "+JSON.stringify(o.path));set(o.path,JSON.parse(JSON.stringify(next)));}
  else if(o.kind==="append"){if(!Array.isArray(x)||x.length!==(reverse?o.after_length:o.before_length))throw Error("JSON append preimage");if(reverse){if(!same(x.slice(o.before_length),o.after))throw Error("JSON append suffix");x.splice(o.before_length);}else x.push(...JSON.parse(JSON.stringify(o.after)));}
  else {const parent=get(o.path.slice(0,-1)),key=o.path[o.path.length-1],adding=(o.kind==="add")!==reverse;if(adding){if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("JSON add preimage");parent[key]=JSON.parse(JSON.stringify(reverse?o.before:o.after));}else {if(!same(parent[key],reverse?o.after:o.before))throw Error("JSON remove preimage");delete parent[key];}}
 }
 for(const o of [...d.key_orders].sort((a,b)=>b.path.length-a.path.length)){const x=get(o.path),keys=reverse?o.before:o.after;if(Object.keys(x).length!==keys.length||keys.some(k=>!Object.prototype.hasOwnProperty.call(x,k)))throw Error("JSON key-order preimage");const next={};for(const k of keys)next[k]=x[k];set(o.path,next);}
 return JSON.stringify(root,null,2)+"\n";
}
