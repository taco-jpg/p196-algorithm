function exactMetadataDelta(beforeText,afterText){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),ops=[],orders=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),copy=x=>JSON.parse(JSON.stringify(x));
 function walk(a,b,path){
  if(same(a,b))return;
  if(Array.isArray(a)&&Array.isArray(b)){
   const n=Math.min(a.length,b.length);for(let i=0;i<n;i++)walk(a[i],b[i],[...path,i]);
   for(let i=a.length-1;i>=b.length;i--)ops.push({op:"remove",path:[...path,i],before:a[i]});
   for(let i=a.length;i<b.length;i++)ops.push({op:"add",path:[...path,i],after:b[i]});return;
  }
  if(obj(a)&&obj(b)){
   const ak=Object.keys(a),bk=Object.keys(b);if(!same(ak,bk))orders.push({path,before_keys:ak,after_keys:bk});
   for(const k of ak){if(!Object.prototype.hasOwnProperty.call(b,k))ops.push({op:"remove",path:[...path,k],before:a[k]});else walk(a[k],b[k],[...path,k]);}
   for(const k of bk)if(!Object.prototype.hasOwnProperty.call(a,k))ops.push({op:"add",path:[...path,k],after:b[k]});return;
  }
  ops.push({op:"replace",path,before:a,after:b});
 }
 walk(before,after,[]);
 function apply(original,reverse){
  let value=copy(original);const get=path=>path.reduce((x,k)=>x[k],value);
  const list=reverse?[...ops].reverse():ops;
  for(const op of list){
   const kind=reverse?({add:"remove",remove:"add",replace:"replace"})[op.op]:op.op;
   const old=reverse?op.after:op.before,next=reverse?op.before:op.after;
   if(op.path.length===0){if(kind!=="replace"||!same(value,old))throw Error("root preimage");value=copy(next);continue;}
   const parent=get(op.path.slice(0,-1)),key=op.path.at(-1);
   if(kind!=="add"&&!same(parent[key],old))throw Error("operation preimage "+JSON.stringify(op.path));
   if(kind==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(kind==="add"){if(Array.isArray(parent))parent.splice(key,0,copy(next));else {if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("add exists");parent[key]=copy(next);}}
   else parent[key]=copy(next);
  }
  for(const group of [...orders].sort((a,b)=>b.path.length-a.path.length)){
   const keys=reverse?group.before_keys:group.after_keys,target=get(group.path);
   if(!obj(target)||!same([...Object.keys(target)].sort(),[...keys].sort()))throw Error("order keys");
   const ordered={};for(const k of keys)ordered[k]=target[k];
   if(group.path.length===0)value=ordered;else get(group.path.slice(0,-1))[group.path.at(-1)]=ordered;
  }
  return JSON.stringify(value,null,2)+"\n";
 }
 if(apply(before,false)!==afterText)throw Error("metadata whole forward");
 if(apply(after,true)!==beforeText)throw Error("metadata whole inverse");
 return {operations:ops,object_order_groups:orders,operation_count:ops.length,order_group_count:orders.length,whole_forward:true,whole_inverse:true};
}
