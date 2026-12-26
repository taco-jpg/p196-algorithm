(function applyMetadataDelta(value,operations,inverse) {
 const out=JSON.parse(JSON.stringify(value)),seq=inverse?operations.slice().reverse():operations;
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),clone=x=>JSON.parse(JSON.stringify(x));
 for(const op of seq){let p=out;for(const k of op.path.slice(0,-1))p=p[k];const k=op.path.at(-1);
  if(op.op==="replace"){const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   if(!same(p[k],before))throw Error("replace preimage "+op.path.join("/"));p[k]=clone(after);
  }else if(op.op==="add"){if(inverse){if(!same(p[k],op.after))throw Error("remove preimage");if(Array.isArray(p)){if(k!==p.length-1)throw Error("remove index");p.pop();}else delete p[k];
   }else{if(Array.isArray(p)){if(k!==p.length)throw Error("append index");p.push(clone(op.after));}else{if(Object.hasOwn(p,k))throw Error("add existing");p[k]=clone(op.after);}}
  }else throw Error("operation");
 }return out;
})
