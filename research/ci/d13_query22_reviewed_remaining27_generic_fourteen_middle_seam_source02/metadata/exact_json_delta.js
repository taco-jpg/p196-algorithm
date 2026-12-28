function exactJsonDelta(name,before,after,baseline,current){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),ops=[],orders=[];
 function walk(a,b,path){
  if(same(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)walk(a[i],b[i],path.concat(i));return;}
  if(Array.isArray(a)&&Array.isArray(b)&&b.length>a.length&&a.every((x,i)=>same(x,b[i]))){for(let i=a.length;i<b.length;i++)ops.push({path:path.concat(i),before_present:false,after_present:true,after:b[i]});return;}
  if(plain(a)&&plain(b)){
   const ak=Object.keys(a),bk=Object.keys(b),as=new Set(ak),bs=new Set(bk);
   if(!same(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak)if(!bs.has(k))ops.push({path:path.concat(k),before_present:true,after_present:false,before:a[k]});
   for(const k of bk)if(!as.has(k))ops.push({path:path.concat(k),before_present:false,after_present:true,after:b[k]});else walk(a[k],b[k],path.concat(k));
   return;
  }
  ops.push({path,before_present:true,after_present:true,before:a,after:b});
 }
 walk(before,after,[]);
 function apply(input,reverse){
  let root=JSON.parse(JSON.stringify(input));const seq=reverse?ops.slice().reverse():ops;
  for(const o of seq){const exp=reverse?o.after:o.before,val=reverse?o.before:o.after,exists=reverse?o.after_present:o.before_present,present=reverse?o.before_present:o.after_present;if(!o.path.length){if(!same(root,exp))throw Error("Root delta mismatch");root=val;continue;}let parent=root;for(const k of o.path.slice(0,-1))parent=parent[k];const k=o.path[o.path.length-1],has=Object.prototype.hasOwnProperty.call(parent,k);if(has!==exists||(has&&!same(parent[k],exp)))throw Error("Delta operand "+JSON.stringify(o.path));if(present)parent[k]=JSON.parse(JSON.stringify(val));else if(Array.isArray(parent))parent.splice(Number(k),1);else delete parent[k];}
  for(const o of orders.slice().sort((a,b)=>b.path.length-a.path.length)){const keys=reverse?o.before:o.after;let value=root;for(const k of o.path)value=value[k];const currentKeys=Object.keys(value),wanted=new Set(keys);if(currentKeys.length!==keys.length||currentKeys.some(k=>!wanted.has(k)))throw Error("Delta key order membership");const reordered=Object.fromEntries(keys.map(k=>[k,value[k]]));if(!o.path.length)root=reordered;else{let parent=root;for(const k of o.path.slice(0,-1))parent=parent[k];parent[o.path[o.path.length-1]]=reordered;}}
  return root;
 }
 const forward=apply(before,false),inverse=apply(after,true);if(!same(forward,after)||!same(inverse,before))throw Error("Whole JSON inverse mismatch");
 return{schema:"p196.exact-json-forward-inverse-delta.v1",name,baseline,current,operations:ops,key_orders:orders,forward_exact:true,inverse_exact:true};
}