function python(x){
 if(x===null)return"None";if(x===true)return"True";if(x===false)return"False";
 if(Array.isArray(x))return"["+x.map(python).join(",")+"]";
 if(typeof x==="object")return"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+python(v)).join(",")+"}";
 return JSON.stringify(x);
}
function pyToJson(s){
 let out="",i=0;
 while(i<s.length){
  if(s[i]==='"'){let st=i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}out+=s.slice(st,i);continue;}
  if(/[A-Za-z_]/.test(s[i])){let st=i++;while(i<s.length&&/[A-Za-z0-9_]/.test(s[i]))i++;let tok=s.slice(st,i);out+=({True:"true",False:"false",None:"null"}[tok]??tok);continue;}
  out+=s[i++];
 }
 return JSON.parse(out);
}
function metadataDelta(before,after){
 const operations=[],orders=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,path){
  if(same(a,b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b);if(!same(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak)if(!(k in b))operations.push({op:"remove",path:[...path,k],before:a[k]});
   for(const k of bk)if(!(k in a))operations.push({op:"add",path:[...path,k],after:b[k]});else walk(a[k],b[k],[...path,k]);
  }else operations.push({op:"replace",path,before:a,after:b});
 }
 walk(before,after,[]);return {operations,orders};
}
function applyMetadata(input,delta,inverse=false){
 let out=JSON.parse(JSON.stringify(input));
 const list=inverse?[...delta.operations].reverse():delta.operations;
 for(const op of list){
  const mode=inverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;
  const value=inverse?op.before:op.after;
  if(op.path.length===0){out=JSON.parse(JSON.stringify(value));continue;}
  let parent=out;for(const k of op.path.slice(0,-1))parent=parent[k];
  const k=op.path.at(-1);if(mode==="remove")delete parent[k];else parent[k]=JSON.parse(JSON.stringify(value));
 }
 for(const order of [...delta.orders].sort((a,b)=>b.path.length-a.path.length)){
  let obj=out;for(const k of order.path)obj=obj[k];
  const keys=inverse?order.before:order.after,newObject={};for(const k of keys)newObject[k]=obj[k];
  if(order.path.length===0)out=newObject;else{let parent=out;for(const k of order.path.slice(0,-1))parent=parent[k];parent[order.path.at(-1)]=newObject;}
 }
 return out;
}