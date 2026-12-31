
return {
 jsonDelta(oldValue,newValue) {
  const esc=x=>x.replace(/~/g,"~0").replace(/\//g,"~1"),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  function one(a,b,path,ops,orders){
   if(eq(a,b))return;
   if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)){ops.push({op:"replace",path,value:b});return;}
   if(Array.isArray(a)){
    const n=Math.min(a.length,b.length);for(let i=0;i<n;i++)one(a[i],b[i],path+"/"+i,ops,orders);
    for(let i=a.length-1;i>=b.length;i--)ops.push({op:"remove",path:path+"/"+i});
    for(let i=a.length;i<b.length;i++)ops.push({op:"add",path:path+"/"+i,value:b[i]});
   }else{
    const ka=Object.keys(a),kb=Object.keys(b);
    for(const k of ka)if(!Object.prototype.hasOwnProperty.call(b,k))ops.push({op:"remove",path:path+"/"+esc(k)});
    for(const k of kb)if(!Object.prototype.hasOwnProperty.call(a,k))ops.push({op:"add",path:path+"/"+esc(k),value:b[k]});else one(a[k],b[k],path+"/"+esc(k),ops,orders);
    if(!eq(ka,kb))orders.push({path,keys:kb});
   }
  }
  const forward=[],inverse=[],forward_orders=[],inverse_orders=[];
  one(oldValue,newValue,"",forward,forward_orders);one(newValue,oldValue,"",inverse,inverse_orders);
  return {forward,inverse,forward_orders,inverse_orders};
 },
 applyJsonDelta(value,ops,orders) {
  let v=JSON.parse(JSON.stringify(value));
  const parts=p=>p===""?[]:p.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));
  const at=p=>parts(p).reduce((x,k)=>x[k],v);
  for(const op of ops){const p=parts(op.path);if(!p.length){if(op.op==="remove")throw Error("root remove");v=JSON.parse(JSON.stringify(op.value));continue;}const k=p.pop(),parent=p.reduce((x,t)=>x[t],v);if(op.op==="remove"){if(Array.isArray(parent))parent.splice(Number(k),1);else delete parent[k];}else{const x=JSON.parse(JSON.stringify(op.value));if(op.op==="add"&&Array.isArray(parent))parent.splice(Number(k),0,x);else parent[k]=x;}}
  for(const order of orders){const old=at(order.path),rebuilt=Object.fromEntries(order.keys.map(k=>[k,old[k]]));const p=parts(order.path);if(!p.length)v=rebuilt;else{const k=p.pop();p.reduce((x,t)=>x[t],v)[k]=rebuilt;}}
  return v;
 },
 applyTextGroups(raw,groups,reverse=false) {
  let text=raw;const xs=reverse?[...groups].reverse():groups;
  for(const g of xs){const from=reverse?g.new_text:g.old_text,to=reverse?g.old_text:g.new_text;if(text.split(from).length-1!==g.occurrences)throw Error("Exact text group cardinality:"+g.label);text=text.split(from).join(to);}
  return text;
 }
};