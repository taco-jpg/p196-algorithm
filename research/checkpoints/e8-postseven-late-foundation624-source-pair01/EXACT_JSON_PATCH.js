function exactJSONMetadataInverse(before,after){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const changes=[];
 const walk=(a,b,path)=>{
  if(eq(a,b))return;
  const oa=a!==null&&typeof a==="object",ob=b!==null&&typeof b==="object";
  const ka=oa?Object.keys(a):[],kb=ob?Object.keys(b):[];
  const orderForward=ka.filter(k=>kb.includes(k)).concat(kb.filter(k=>!ka.includes(k)));
  const orderReverse=kb.filter(k=>ka.includes(k)).concat(ka.filter(k=>!kb.includes(k)));
  const ordersPreserved=eq(orderForward,kb)&&eq(orderReverse,ka);
  if(oa&&ob&&ordersPreserved&&Array.isArray(a)===Array.isArray(b)&&(!Array.isArray(a)||a.length===b.length)){
   for(const k of Object.keys(a)){if(Object.prototype.hasOwnProperty.call(b,k))walk(a[k],b[k],path.concat(k));else changes.push({path:path.concat(k),old_exists:true,new_exists:false,old:clone(a[k])});}
   for(const k of Object.keys(b))if(!Object.prototype.hasOwnProperty.call(a,k))changes.push({path:path.concat(k),old_exists:false,new_exists:true,new:clone(b[k])});
  }else changes.push({path,old_exists:true,new_exists:true,old:clone(a),new:clone(b)});
 };
 walk(before,after,[]);
 const apply=(input,forward)=>{
  let out=clone(input);
  for(const c of forward?changes:changes.slice().reverse()){
   const from=forward?"old":"new",to=forward?"new":"old",fe=c[from+"_exists"],te=c[to+"_exists"];
   if(c.path.length===0){if(!eq(out,c[from]))throw Error("Metadata root mismatch");out=clone(c[to]);continue;}
   let holder=out;for(const k of c.path.slice(0,-1))holder=holder[k];
   const key=c.path.at(-1),has=Object.prototype.hasOwnProperty.call(holder,key);
   if(has!==fe||(has&&!eq(holder[key],c[from])))throw Error("Metadata inverse mismatch "+c.path.join("/"));
   if(te)holder[key]=clone(c[to]);else delete holder[key];
  }
  return out;
 };
 if(!eq(apply(before,true),after)||!eq(apply(after,false),before))throw Error("Metadata inverse does not restore exact ordered JSON");
 return {changes,forward_exact:true,reverse_exact:true};
}
