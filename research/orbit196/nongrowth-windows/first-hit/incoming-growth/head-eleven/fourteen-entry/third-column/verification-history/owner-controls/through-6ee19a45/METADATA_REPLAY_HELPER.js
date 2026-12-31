function replayMetadataDelta(body,ops,reverse){const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let cur=JSON.parse(body);const c=x=>JSON.parse(JSON.stringify(x)),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,equal=(a,b)=>eq(canon(a),canon(b));
  for(const original of reverse?[...ops].reverse():ops){const o=reverse?{...original,op:original.op==="add"?"remove":original.op==="remove"?"add":original.op,before:original.after,after:original.before}:original;let par=cur;for(const k of o.path.slice(0,-1))par=par[k];const k=o.path.at(-1),v=o.path.length?par[k]:cur;
   if(o.op==="order"){if(!eq(Object.keys(v),o.before))throw Error("order preimage");const z=Object.fromEntries(o.after.map(k=>[k,v[k]]));if(o.path.length)par[k]=z;else cur=z;continue;}
   if(o.path.length===0)throw Error("root value edit");
   if(o.op==="add"){if(Array.isArray(par))par.splice(k,0,c(o.after));else{if(Object.hasOwn(par,k))throw Error("add preimage");const es=Object.entries(par);es.splice(o.insert_at,0,[k,c(o.after)]);for(const old of Object.keys(par))delete par[old];Object.assign(par,Object.fromEntries(es));}continue;}
   if(!equal(v,o.before))throw Error("value preimage");
   if(o.op==="remove"){if(Array.isArray(par))par.splice(k,1);else delete par[k];}else if(o.op==="replace")par[k]=c(o.after);else throw Error("metadata operation");
  }return JSON.stringify(cur,null,2)+"\n";
 }
