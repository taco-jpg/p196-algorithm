function deltaApply(value,ops,reverse,H){
 let root=JSON.parse(JSON.stringify(value));
 const eq=(a,b)=>H.canon(a)===H.canon(b),copy=v=>JSON.parse(JSON.stringify(v));
 function slot(path){let p=root;for(const k of path.slice(0,-1))p=p[k];return[p,path.at(-1)];}
 for(const op of (reverse?[...ops].reverse():ops)){
  if(op.op==="order"){let at=root;for(const k of op.path)at=at[k];const from=reverse?op.after:op.before,to=reverse?op.before:op.after;
   if(!eq(Object.keys(at),from)||from.length!==to.length||new Set(to).size!==to.length||to.some(k=>!Object.hasOwn(at,k)))throw Error("Order context "+JSON.stringify(op.path));
   const v=Object.fromEntries(to.map(k=>[k,at[k]]));if(op.path.length){const[p,k]=slot(op.path);p[k]=v;}else root=v;continue;
  }
  if(!op.path.length)throw Error("Root value replacement");
  const [p,k]=slot(op.path),type=reverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op,from=reverse?op.after:op.before,to=reverse?op.before:op.after;
  if(type==="replace"||type==="remove"){if(!Object.hasOwn(p,k)||!eq(p[k],from))throw Error("Delta context "+JSON.stringify(op.path));}
  if(type==="replace")p[k]=copy(to);
  else if(type==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
  else if(type==="add"){
   if(Array.isArray(p)){if(typeof k!=="number"||k<0||k>p.length)throw Error("Array index");p.splice(k,0,copy(to));}
   else{if(Object.hasOwn(p,k))throw Error("Existing add");const entries=Object.entries(p),at=reverse?op.insert_at:op.insert_at;
    if(at===undefined)p[k]=copy(to);else{if(!Number.isInteger(at)||at<0||at>entries.length)throw Error("Insertion index");entries.splice(at,0,[k,copy(to)]);const v=Object.fromEntries(entries);if(op.path.length===1)root=v;else{const[q,j]=slot(op.path.slice(0,-1));q[j]=v;}}
   }
  }else throw Error("Unknown delta op");
 }
 return root;
}