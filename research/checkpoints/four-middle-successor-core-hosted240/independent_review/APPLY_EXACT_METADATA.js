function(raw,group,inverse){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let obj=JSON.parse(raw);
 for(const op of inverse?[...group.operations].reverse():group.operations){
  const kind=inverse?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op;
  const expect=op[inverse?"after":"before"],value=op[inverse?"before":"after"];
  if(op.path.length===0){if(kind!=="replace"||!eq(obj,expect))throw Error("Root metadata preimage");obj=value;continue;}
  let parent=obj;for(const key of op.path.slice(0,-1)){if(parent===null||typeof parent!=="object"||!Object.hasOwn(parent,key))throw Error("Missing metadata parent");parent=parent[key];}
  const key=op.path[op.path.length-1],present=Object.hasOwn(parent,key);
  if(kind==="add"){if(present)throw Error("Existing metadata add");if(Array.isArray(parent)){if(key!==parent.length)throw Error("Nonterminal array add");parent.push(value);}else parent[key]=value;}
  else{if(!present||!eq(parent[key],expect))throw Error("Metadata preimage "+op.path.join("."));if(kind==="replace")parent[key]=value;else if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
 }
 for(const order of [...group.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){
  let item=obj;for(const key of order.path)item=item[key];
  const keys=order[inverse?"before":"after"];
  if(!eq(Object.keys(item).sort(),[...keys].sort()))throw Error("Metadata key set");
  const next=Object.fromEntries(keys.map(k=>[k,item[k]]));
  if(order.path.length===0)obj=next;else{let p=obj;for(const k of order.path.slice(0,-1))p=p[k];p[order.path.at(-1)]=next;}
 }
 return JSON.stringify(obj,null,group.indent_spaces)+(group.trailing_LF?"\n":"");
}
