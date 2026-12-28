function exactJSONDelta(beforeText,afterText,G){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),groups=[],orders=[];
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),object=v=>v!==null&&typeof v==="object"&&!Array.isArray(v);
 function walk(a,z,path){
  if(equal(a,z))return;
  if(object(a)&&object(z)){
   const ak=Object.keys(a),zk=Object.keys(z);if(!equal(ak,zk))orders.push({path,before:ak,after:zk});
   for(const k of [...new Set([...ak,...zk])]){
    const aa=Object.prototype.hasOwnProperty.call(a,k),zz=Object.prototype.hasOwnProperty.call(z,k);
    if(!aa||!zz){const r={path:[...path,k],before_present:aa,after_present:zz};if(aa)r.before=a[k];if(zz)r.after=z[k];groups.push(r);}
    else walk(a[k],z[k],[...path,k]);
   }
  }else if(Array.isArray(a)&&Array.isArray(z)&&a.length===z.length){for(let i=0;i<a.length;i++)walk(a[i],z[i],[...path,i]);}
  else groups.push({path,before_present:true,after_present:true,before:a,after:z});
 }
 walk(before,after,[]);
 const d={schema:"p196.complete-JSON-metadata-exact-inverse.v1",before:G.textPin(beforeText),after:G.textPin(afterText),serialization:"JSON.stringify(value,null,2) plus LF; every changed object key order explicit",groups,object_key_orders:orders};
 function apply(text,reverse){
  let obj=JSON.parse(text);const seq=reverse?[...groups].reverse():groups;
  for(const q of seq){const from=reverse?"after":"before",to=reverse?"before":"after";if(!q.path.length){if(!equal(obj,q[from]))throw Error("root mismatch");obj=q[to];continue;}
   let parent=obj;for(const k of q.path.slice(0,-1))parent=parent[k];const key=q.path.at(-1),present=Object.prototype.hasOwnProperty.call(parent,key);
   if(present!==q[from+"_present"]||(present&&!equal(parent[key],q[from])))throw Error("before mismatch "+q.path.join("/"));
   if(q[to+"_present"])parent[key]=q[to];else delete parent[key];
  }
  for(const q of [...orders].sort((a,z)=>z.path.length-a.path.length)){
   let node=obj;for(const k of q.path)node=node[k];const keys=q[reverse?"before":"after"];if(Object.keys(node).length!==keys.length||keys.some(k=>!Object.prototype.hasOwnProperty.call(node,k)))throw Error("key order scope mismatch");
   const ordered=Object.fromEntries(keys.map(k=>[k,node[k]]));if(!q.path.length)obj=ordered;else{let parent=obj;for(const k of q.path.slice(0,-1))parent=parent[k];parent[q.path.at(-1)]=ordered;}
  }return JSON.stringify(obj,null,2)+"\n";
 }
 if(apply(beforeText,false)!==afterText||apply(afterText,true)!==beforeText)throw Error("full exact JSON inverse failed");
 return d;
}
