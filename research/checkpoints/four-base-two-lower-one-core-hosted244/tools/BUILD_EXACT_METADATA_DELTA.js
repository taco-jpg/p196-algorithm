function buildExactMetadataDelta(beforeFiles, afterFiles, paths, H) {
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
  const esc=s=>s.replaceAll("~","~0").replaceAll("/","~1");
  const tokens=p=>p===""?[]:p.slice(1).split("/").map(x=>x.replaceAll("~1","/").replaceAll("~0","~"));
  function get(root,p){let v=root;for(const k of tokens(p))v=v[k];return v;}
  function set(root,p,v,remove){const a=tokens(p);if(!a.length)return remove?undefined:clone(v);let o=root;for(const k of a.slice(0,-1))o=o[k];if(remove)delete o[a.at(-1)];else o[a.at(-1)]=clone(v);return root;}
  function reorder(root,p,keys){const o=get(root,p),n={};if(!o||!object(o))throw new Error("Order location missing "+p);if(keys.length!==Object.keys(o).length||keys.some(k=>!Object.hasOwn(o,k)))throw new Error("Order keys mismatch "+p);for(const k of keys)n[k]=o[k];return set(root,p,n,false);}
  const documents=[];
  for(const path of paths) {
    const beforeText=beforeFiles[path],afterText=afterFiles[path],a=beforeText===undefined?null:JSON.parse(beforeText),b=JSON.parse(afterText),operations=[],orders=[];
    if(beforeText!==undefined&&JSON.stringify(a,null,2)+"\n"!==beforeText)throw new Error("Noncanonical baseline metadata "+path);
    if(JSON.stringify(b,null,2)+"\n"!==afterText)throw new Error("Noncanonical current metadata "+path);
    function diff(x,y,p){
      if(equal(x,y))return;
      if(object(x)&&object(y)){
        const xk=Object.keys(x),yk=Object.keys(y);
        if(!equal(xk,yk))orders.push({pointer:p,before:xk,after:yk});
        for(const k of xk)if(!Object.hasOwn(y,k))operations.push({op:"remove",pointer:p+"/"+esc(k),before:clone(x[k])});
        for(const k of yk)if(!Object.hasOwn(x,k))operations.push({op:"add",pointer:p+"/"+esc(k),after:clone(y[k])});
        for(const k of xk)if(Object.hasOwn(y,k))diff(x[k],y[k],p+"/"+esc(k));
      } else operations.push({op:"replace",pointer:p,before:clone(x),after:clone(y)});
    }
    diff(a,b,"");
    function apply(original,inverse){
      let out=clone(original);
      const ops=inverse?[...operations].reverse():operations;
      for(const o of ops){
        if(!inverse){
          if(o.op!=="add"&&!equal(get(out,o.pointer),o.before))throw new Error("Forward preimage mismatch "+path+o.pointer);
          out=set(out,o.pointer,o.after,o.op==="remove");
        }else{
          if(o.op!=="remove"&&!equal(get(out,o.pointer),o.after))throw new Error("Inverse preimage mismatch "+path+o.pointer);
          out=set(out,o.pointer,o.before,o.op==="add");
        }
      }
      const order=[...orders].sort((x,y)=>tokens(y.pointer).length-tokens(x.pointer).length);
      for(const o of order)out=reorder(out,o.pointer,inverse?o.before:o.after);
      return out;
    }
    const f=JSON.stringify(apply(a,false),null,2)+"\n",r=JSON.stringify(apply(b,true),null,2)+"\n";
    if(f!==afterText||r!==(beforeText??"null\n"))throw new Error("Whole metadata inverse mismatch "+path);
    documents.push({path,before:beforeText===undefined?null:H.fingerprint(beforeText),after:H.fingerprint(afterText),introduced_document:beforeText===undefined,operations,order_groups:orders,whole_forward:true,whole_inverse:true});
  }
  return {schema:"p196-native244repair01-exact-metadata-delta-v1",document_count:documents.length,operation_count:documents.reduce((n,d)=>n+d.operations.length,0),order_group_count:documents.reduce((n,d)=>n+d.order_groups.length,0),documents,interpretation:"Pure JSON data transformations only. Missing baseline documents invert to the explicit null document; they do not modify the operative ACTIVATION.json.",native:0,provider:0,ref:0};
}