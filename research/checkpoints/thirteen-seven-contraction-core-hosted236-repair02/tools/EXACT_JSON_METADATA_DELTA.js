
function metadataDelta(beforeText,afterText){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),operations=[],orders=[];
 const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(a,b,path,ap=true,bp=true){
  if(ap&&bp&&JSON.stringify(a)===JSON.stringify(b))return;
  if(ap&&bp&&obj(a)&&obj(b)){
   const ak=Object.keys(a),bk=Object.keys(b);if(JSON.stringify(ak)!==JSON.stringify(bk))orders.push({path,before_keys:ak,after_keys:bk});
   for(const k of new Set([...ak,...bk]))walk(a[k],b[k],path.concat(k),Object.hasOwn(a,k),Object.hasOwn(b,k));return;
  }
  const row={path,before_present:ap,after_present:bp};if(ap)row.before=a;if(bp)row.after=b;operations.push(row);
 }
 walk(before,after,[]);
 const apply=(text,way)=>{
  let value=JSON.parse(text);const from=way==="forward"?"before":"after",to=way==="forward"?"after":"before";
  for(const op of way==="forward"?operations:[...operations].reverse()){
   if(!op.path.length){if(JSON.stringify(value)!==JSON.stringify(op[from]))throw Error("root preimage");value=op[to];continue;}
   let parent=value;for(const k of op.path.slice(0,-1))parent=parent[k];const key=op.path.at(-1);
   if(Object.hasOwn(parent,key)!==op[from+"_present"]||(Object.hasOwn(parent,key)&&JSON.stringify(parent[key])!==JSON.stringify(op[from])))throw Error("preimage "+op.path.join("."));
   if(op[to+"_present"])parent[key]=op[to];else delete parent[key];
  }
  for(const row of [...orders].sort((a,b)=>b.path.length-a.path.length)){
   let at=value;for(const k of row.path)at=at[k];const keys=row[to+"_keys"];
   if(JSON.stringify(Object.keys(at).sort())!==JSON.stringify([...keys].sort()))throw Error("key order set");
   const ordered=Object.fromEntries(keys.map(k=>[k,at[k]]));
   if(!row.path.length)value=ordered;else{let parent=value;for(const k of row.path.slice(0,-1))parent=parent[k];parent[row.path.at(-1)]=ordered;}
  }
  return JSON.stringify(value,null,2)+"\n";
 };
 return{operations,key_order_groups:orders,exact_forward:apply(beforeText,"forward")===afterText,exact_inverse:apply(afterText,"inverse")===beforeText};
}
