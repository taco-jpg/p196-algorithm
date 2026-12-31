function makeJsonDelta(before,after){
 const operations=[],orders=[],clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,path){
  if(same(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){
   const n=Math.min(a.length,b.length);for(let i=0;i<n;i++)walk(a[i],b[i],[...path,i]);
   for(let i=a.length-1;i>=b.length;i--)operations.push({path:[...path,i],before_exists:true,after_exists:false,before:clone(a[i])});
   for(let i=a.length;i<b.length;i++)operations.push({path:[...path,i],before_exists:false,after_exists:true,after:clone(b[i])});return;
  }
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   if(!same(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak){if(!(k in b))operations.push({path:[...path,k],before_exists:true,after_exists:false,before:clone(a[k])});else walk(a[k],b[k],[...path,k]);}
   for(const k of bk)if(!(k in a))operations.push({path:[...path,k],before_exists:false,after_exists:true,after:clone(b[k])});return;
  }
  operations.push({path,before_exists:true,after_exists:true,before:clone(a),after:clone(b)});
 }
 walk(before,after,[]);return{operations,orders};
}
function applyJsonDelta(base,delta,inverse){
 const clone=x=>JSON.parse(JSON.stringify(x));let obj=clone(base);
 const ops=inverse?[...delta.operations].reverse():delta.operations;
 for(const op of ops){
  const existed=inverse?op.after_exists:op.before_exists,wants=inverse?op.before_exists:op.after_exists,value=inverse?op.before:op.after;
  if(!op.path.length){obj=clone(value);continue;}
  let at=obj;for(const k of op.path.slice(0,-1))at=at[k];const k=op.path[op.path.length-1];
  if(Array.isArray(at)){if(!wants)at.splice(k,1);else if(!existed)at.splice(k,0,clone(value));else at[k]=clone(value);}
  else if(!wants)delete at[k];else at[k]=clone(value);
 }
 for(const order of [...delta.orders].sort((a,b)=>b.path.length-a.path.length)){
  let at=obj;for(const k of order.path)at=at[k];const keys=inverse?order.before:order.after;
  if(keys.length!==Object.keys(at).length||keys.some(k=>!(k in at)))throw Error("Object order mismatch");
  const ordered=Object.fromEntries(keys.map(k=>[k,at[k]]));
  if(!order.path.length)obj=ordered;else{let p=obj;for(const k of order.path.slice(0,-1))p=p[k];p[order.path[order.path.length-1]]=ordered;}
 }
 return obj;
}
