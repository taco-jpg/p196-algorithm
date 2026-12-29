function make228Review(H, prior) {
  const checks = (prior || []).slice();
  const ids = new Set(checks.map(x => x.id));
  const canon = H.canon;
  function same(a,b) { return canon(a) === canon(b); }
  function add(id, pass, details) {
    if (ids.has(id)) throw new Error("Already observed; do not rerun: "+id);
    const row = {id,pass:!!pass};
    if (details !== undefined) row.details=details;
    checks.push(row); ids.add(id);
    return !!pass;
  }
  function get(o,path) { for (const p of path) { if (o===null||typeof o!=="object"||!Object.hasOwn(o,p)) throw new Error("Missing path "+JSON.stringify(path)); o=o[p]; } return o; }
  function parent(o,path) { if(!path.length) throw new Error("Root value edit is unsupported"); return [get(o,path.slice(0,-1)),path[path.length-1]]; }
  function apply(text, record, inverse) {
    let value=JSON.parse(text);
    const ops=inverse ? record.operations.slice().reverse().map(x=>x.kind==="append"?{...x,kind:"truncate"}:{...x,kind:x.kind==="add"?"remove":x.kind==="remove"?"add":x.kind,before:x.after,after:x.before}) : record.operations;
    for (const op of ops) {
      if(op.kind==="append"||op.kind==="truncate") {
        const arr=get(value,op.path);
        if(!Array.isArray(arr)||!Array.isArray(op.after)||op.after_length!==op.before_length+op.after.length)throw new Error("Invalid array suffix operation");
        if(op.kind==="append") {if(arr.length!==op.before_length)throw new Error("Append prefix length differs");arr.push(...op.after);}
        else {if(arr.length!==op.after_length||!same(arr.slice(op.before_length),op.after))throw new Error("Truncate exact suffix differs");arr.length=op.before_length;}
        continue;
      }
      const [p,k]=parent(value,op.path), present=Object.hasOwn(p,k);
      if(op.kind==="add") { if(present) throw new Error("Add overwrites "+JSON.stringify(op.path)); p[k]=op.after; }
      else if(op.kind==="replace") { if(!present||!same(p[k],op.before)) throw new Error("Replace preimage differs "+JSON.stringify(op.path)); p[k]=op.after; }
      else if(op.kind==="remove") { if(!present||!same(p[k],op.before)) throw new Error("Remove preimage differs "+JSON.stringify(op.path)); if(Array.isArray(p))p.splice(Number(k),1);else delete p[k]; }
      else throw new Error("Unknown operation kind "+op.kind);
    }
    for (const order of record.key_orders || []) {
      const path=order.path, current=get(value,path), wanted=inverse?order.before:order.after;
      if(Array.isArray(current)||current===null||typeof current!=="object")throw new Error("Key order target is not an object");
      if(!same(Object.keys(current).sort(),wanted.slice().sort()))throw new Error("Key order key set differs "+JSON.stringify(path));
      const reordered=Object.fromEntries(wanted.map(k=>[k,current[k]]));
      if(!path.length)value=reordered;else {const [p,k]=parent(value,path);p[k]=reordered;}
    }
    return JSON.stringify(value,null,2)+"\n";
  }
  function pinCheck(id,text,pin) {
    if(typeof text!=="string")return add(id,false,{reason:"Full text unavailable"});
    const actual=H.fingerprint(text);
    return add(id,actual.bytes===pin.bytes&&actual.sha256===pin.sha256&&actual.git_blob_sha1===pin.git_blob_sha1,{actual,expected:pin});
  }
  function inverse(id,before,after,record) {
    pinCheck(id+"/before",before,record.before);pinCheck(id+"/after",after,record.after);
    let fwd,rev,error;
    try{fwd=apply(before,record,false);rev=apply(after,record,true);}catch(e){error=String(e.message||e);}
    add(id+"/forward",!error&&fwd===after,error?{error}:undefined);
    add(id+"/inverse",!error&&rev===before,error?{error}:undefined);
  }
  return {checks,add,same,get,apply,pinCheck,inverse};
}
