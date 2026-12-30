function makeExactMetadataDelta(before,after){
 const operations=[],orders=[];
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(a,b,path){
  if(same(a,b))return;
  if(obj(a)&&obj(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   if(!same(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak)if(!Object.hasOwn(b,k))operations.push({path:[...path,k],before_exists:true,before:a[k],after_exists:false});
   for(const k of bk)if(!Object.hasOwn(a,k))operations.push({path:[...path,k],before_exists:false,after_exists:true,after:b[k]});else walk(a[k],b[k],[...path,k]);
  }else operations.push({path,before_exists:true,before:a,after_exists:true,after:b});
 }
 walk(before,after,[]);return{operations,orders};
}
function applyExactMetadataDelta(input,delta,reverse=false){
 let out=JSON.parse(JSON.stringify(input));
 const clone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const get=p=>p.reduce((v,k)=>v[k],out);
 for(const op of reverse?[...delta.operations].reverse():delta.operations){
  const from=reverse?"after":"before",to=reverse?"before":"after";
  const p=op.path;
  if(p.length===0){if(op[from+"_exists"]&&!same(out,op[from]))throw Error("root preimage");out=clone(op[to]);continue;}
  const parent=get(p.slice(0,-1)),key=p[p.length-1],exists=Object.hasOwn(parent,key);
  if(exists!==op[from+"_exists"]||(exists&&!same(parent[key],op[from])))throw Error("metadata preimage "+p.join("."));
  if(op[to+"_exists"])parent[key]=clone(op[to]);else delete parent[key];
 }
 const orders=[...delta.orders].sort((a,b)=>b.path.length-a.path.length);
 for(const o of orders){
  const keys=o[reverse?"before":"after"],node=get(o.path);
  if(keys.length!==Object.keys(node).length||keys.some(k=>!Object.hasOwn(node,k)))throw Error("metadata order set");
  const ordered=Object.fromEntries(keys.map(k=>[k,node[k]]));
  if(o.path.length===0)out=ordered;else get(o.path.slice(0,-1))[o.path[o.path.length-1]]=ordered;
 }return out;
}
return {diff:makeExactMetadataDelta,apply:applyExactMetadataDelta};