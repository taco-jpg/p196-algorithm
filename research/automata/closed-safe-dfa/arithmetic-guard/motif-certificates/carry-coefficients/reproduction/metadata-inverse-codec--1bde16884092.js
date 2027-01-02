function exactMetadataDelta(beforeRaw,afterRaw,beforePin,afterPin){
 const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw),changes=[],orders=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,path){
  if(eq(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)walk(a[i],b[i],path.concat(i));return;}
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b);if(!eq(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of new Set([...ak,...bk])){const ae=Object.hasOwn(a,k),be=Object.hasOwn(b,k);if(ae&&be)walk(a[k],b[k],path.concat(k));else changes.push({path:path.concat(k),before_exists:ae,after_exists:be,...(ae?{before:a[k]}:{}),...(be?{after:b[k]}:{})});}return;
  }
  changes.push({path,before_exists:true,after_exists:true,before:a,after:b});
 }
 walk(before,after,[]);
 function apply(base,forward){
  let root=JSON.parse(JSON.stringify(base));const get=p=>p.reduce((x,k)=>x[k],root);
  const set=(p,v,exists=true)=>{if(!p.length){root=v;return;}const parent=get(p.slice(0,-1));if(exists)parent[p.at(-1)]=v;else delete parent[p.at(-1)];};
  for(const c of forward?changes:[...changes].reverse()){const exists=forward?c.after_exists:c.before_exists,v=forward?c.after:c.before;set(c.path,exists?JSON.parse(JSON.stringify(v)):undefined,exists);}
  for(const r of [...orders].sort((a,b)=>b.path.length-a.path.length)){const old=get(r.path),fresh={};for(const k of forward?r.after:r.before)fresh[k]=old[k];set(r.path,fresh);}
  return JSON.stringify(root,null,2)+"\n";
 }
 const fw=apply(before,true),rv=apply(after,false);if(fw!==afterRaw||rv!==beforeRaw)throw Error("whole metadata inverse mismatch");
 return{before:beforePin,after:afterPin,changes,key_orders:orders,serialization:"JSON.stringify(value,null,2) + LF",whole_forward_exact:true,whole_inverse_exact:true};
}