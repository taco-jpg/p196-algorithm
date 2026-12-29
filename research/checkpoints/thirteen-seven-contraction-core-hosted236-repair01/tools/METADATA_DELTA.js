function metadataDelta236(beforeRaw,afterRaw){
 const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw),operations=[],order_groups=[];
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,path){
  if(equal(a,b))return;
  if(a!==null&&b!==null&&!Array.isArray(a)&&!Array.isArray(b)&&typeof a==="object"&&typeof b==="object"){
   const ak=Object.keys(a),bk=Object.keys(b);if(!equal(ak,bk))order_groups.push({path,before:ak,after:bk});
   for(const k of new Set([...ak,...bk])){const ap=Object.prototype.hasOwnProperty.call(a,k),bp=Object.prototype.hasOwnProperty.call(b,k);
    if(!ap||!bp)operations.push({path:[...path,k],before_present:ap,after_present:bp,...(ap?{before:a[k]}:{}),...(bp?{after:b[k]}:{})});
    else walk(a[k],b[k],[...path,k]);
   }
  }else operations.push({path,before_present:true,after_present:true,before:a,after:b});
 }walk(before,after,[]);
 function apply(v,reverse){
  let x=JSON.parse(JSON.stringify(v));
  for(const z of reverse?[...operations].reverse():operations){const present=reverse?z.before_present:z.after_present,val=reverse?z.before:z.after;if(!z.path.length){x=JSON.parse(JSON.stringify(val));continue;}let p=x;for(const k of z.path.slice(0,-1))p=p[k];if(present)p[z.path.at(-1)]=JSON.parse(JSON.stringify(val));else delete p[z.path.at(-1)];}
  for(const z of order_groups){const keys=reverse?z.before:z.after;let p=x;for(const k of z.path.slice(0,-1))p=p[k];const obj=z.path.length?p[z.path.at(-1)]:x;const ordered={};for(const k of keys)ordered[k]=obj[k];if(z.path.length)p[z.path.at(-1)]=ordered;else x=ordered;}
  return JSON.stringify(x,null,2)+"\n";
 }
 if(apply(before,false)!==afterRaw||apply(after,true)!==beforeRaw)throw Error("metadata raw inverse mismatch");
 return{operations,order_groups,whole_raw_forward_inverse:true};
}
