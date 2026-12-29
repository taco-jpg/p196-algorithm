function exactJsonDelta(beforeText,afterText){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),operations=[],orders=[];
 const isObj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(a,b,path,ap=true,bp=true){
  if(ap&&bp&&JSON.stringify(a)===JSON.stringify(b))return;
  if(ap&&bp&&isObj(a)&&isObj(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   if(JSON.stringify(ak)!==JSON.stringify(bk))orders.push({path,before_keys:ak,after_keys:bk});
   for(const k of [...new Set([...ak,...bk])])walk(a[k],b[k],[...path,k],Object.hasOwn(a,k),Object.hasOwn(b,k));
   return;
  }
  const row={path,before_present:ap,after_present:bp};
  if(ap)row.before=a;if(bp)row.after=b;operations.push(row);
 }
 walk(before,after,[]);
 function apply(text,direction){
  let value=JSON.parse(text);const expectedKey=direction==="forward"?"before":"after",setKey=direction==="forward"?"after":"before";
  const ops=direction==="forward"?operations:[...operations].reverse();
  for(const op of ops){
   if(!op.path.length){const currentPresent=true;if(op[expectedKey+"_present"]!==currentPresent||JSON.stringify(value)!==JSON.stringify(op[expectedKey]))throw Error("root value differs");value=op[setKey];continue;}
   let parent=value;for(const k of op.path.slice(0,-1))parent=parent[k];const key=op.path.at(-1),present=Object.hasOwn(parent,key);
   if(present!==op[expectedKey+"_present"]||(present&&JSON.stringify(parent[key])!==JSON.stringify(op[expectedKey])))throw Error("metadata preimage differs "+op.path.join("."));
   if(op[setKey+"_present"])parent[key]=op[setKey];else delete parent[key];
  }
  for(const row of [...orders].sort((a,b)=>b.path.length-a.path.length)){
   let item=value;for(const k of row.path)item=item[k];const keys=row[direction==="forward"?"after_keys":"before_keys"];
   if(JSON.stringify(Object.keys(item).sort())!==JSON.stringify([...keys].sort()))throw Error("metadata key set differs");
   const ordered=Object.fromEntries(keys.map(k=>[k,item[k]]));
   if(!row.path.length)value=ordered;else{let parent=value;for(const k of row.path.slice(0,-1))parent=parent[k];parent[row.path.at(-1)]=ordered;}
  }
  return JSON.stringify(value,null,2)+"\n";
 }
 const forward=apply(beforeText,"forward"),inverse=apply(afterText,"inverse");
 return {operations,key_order_groups:orders,exact_forward:forward===afterText,exact_inverse:inverse===beforeText};
}
