function applyRecordedMetadata(raw,doc,direction){
 let value=JSON.parse(raw);const e=direction==="forward"?"before":"after",s=direction==="forward"?"after":"before",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const op of direction==="forward"?doc.operations:[...doc.operations].reverse()){
  if(!op.path.length){if(!op[e+"_present"]||!eq(value,op[e]))throw Error("root preimage mismatch");value=op[s];continue;}
  let parent=value;for(const k of op.path.slice(0,-1))parent=parent[k];const k=op.path.at(-1),present=Object.hasOwn(parent,k);
  if(present!==op[e+"_present"]||(present&&!eq(parent[k],op[e])))throw Error("metadata preimage mismatch "+op.path.join("."));
  if(op[s+"_present"])parent[k]=op[s];else delete parent[k];
 }
 for(const row of [...doc.order_groups].sort((a,b)=>b.path.length-a.path.length)){
  let item=value;for(const k of row.path)item=item[k];const keys=row[s];
  if(!eq(Object.keys(item).sort(),[...keys].sort()))throw Error("metadata order keyset mismatch");
  const next=Object.fromEntries(keys.map(k=>[k,item[k]]));if(!row.path.length)value=next;else{let parent=value;for(const k of row.path.slice(0,-1))parent=parent[k];parent[row.path.at(-1)]=next;}
 }
 return JSON.stringify(value,null,2)+"\n";
}