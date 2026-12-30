return function buildSiblingMetadataDelta(H,B,F,paths,aliases,scope) {
 const J=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function diff(a,b,path,ops,orders){
  if(eq(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){
   const n=Math.min(a.length,b.length);
   for(let i=0;i<n;i++)diff(a[i],b[i],path.concat(i),ops,orders);
   for(let i=a.length-1;i>=b.length;i--)ops.push({op:"remove",path:path.concat(i),before:a[i]});
   for(let i=a.length;i<b.length;i++)ops.push({op:"add",path:path.concat(i),after:b[i]});
  }else if(object(a)&&object(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   if(!eq(ak,bk))orders.push({path,before:ak,after:bk});
   for(const k of ak)if(!(k in b))ops.push({op:"remove",path:path.concat(k),before:a[k]});
   for(const k of bk)if(!(k in a))ops.push({op:"add",path:path.concat(k),after:b[k]});else diff(a[k],b[k],path.concat(k),ops,orders);
  }else ops.push({op:"replace",path,before:a,after:b});
 }
 function apply(value,ops,orders,inverse){
  let root=copy(value);
  for(const original of (inverse?ops.slice().reverse():ops)){
   const op=inverse?(original.op==="add"?"remove":original.op==="remove"?"add":"replace"):original.op;
   const replacement=inverse?original.before:original.after,path=original.path;
   if(!path.length){root=copy(replacement);continue;}
   let parent=root;for(const k of path.slice(0,-1))parent=parent[k];const key=path.at(-1);
   if(op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(op==="add"&&Array.isArray(parent))parent.splice(key,0,copy(replacement));
   else parent[key]=copy(replacement);
  }
  for(const g of orders){
   let item=root;for(const k of g.path)item=item[k];
   const keys=inverse?g.before:g.after;
   if(!object(item)||!eq(Object.keys(item).slice().sort(),keys.slice().sort()))throw Error("Order key set mismatch");
   const ordered=Object.fromEntries(keys.map(k=>[k,item[k]]));
   if(!g.path.length)root=ordered;else{let p=root;for(const k of g.path.slice(0,-1))p=p[k];p[g.path.at(-1)]=ordered;}
  }
  return root;
 }
 const docs=paths.map(path=>{
  const a=JSON.parse(B[aliases[path] || path]),b=JSON.parse(F[path]),ops=[],orders=[];
  if(J(a)!==B[aliases[path] || path]||J(b)!==F[path])throw Error("Noncanonical metadata serialization:"+path);
  diff(a,b,[],ops,orders);
  const forward=J(apply(a,ops,orders,false))===F[path],inverse=J(apply(b,ops,orders,true))===B[aliases[path] || path];
  if(!forward||!inverse)throw Error("Metadata inverse mismatch:"+path);
  return {path,before_path:aliases[path] || path,basis:"actually_executed242_frozen_preparation",before:H.fingerprint(B[aliases[path] || path]),after:H.fingerprint(F[path]),operations:ops,object_order_groups:orders,operation_count:ops.length,order_group_count:orders.length,whole_forward:forward,whole_inverse:inverse};
 });
 return {schema:"p196-native"+scope+"-exact-metadata-delta-v1",documents:docs,document_count:docs.length,operation_count:docs.reduce((s,x)=>s+x.operation_count,0),order_group_count:docs.reduce((s,x)=>s+x.order_group_count,0),all_whole_forward:true,all_whole_inverse:true,
 new_documents:["SOURCE_PEER_PUBLICATION_BINDING.json","PREFREEZE_OBSERVATIONS.json"].map(path=>({path,before_absent:true,after:H.fingerprint(F[path])})),
 preimages_preserved_by_standalone_origins:true,no_historical_suite_rerun:true};
};