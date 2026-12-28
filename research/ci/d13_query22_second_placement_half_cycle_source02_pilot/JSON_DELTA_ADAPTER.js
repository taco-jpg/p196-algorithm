function applyExactJsonDelta(input,delta,inverse=false){
 const obj=JSON.parse(JSON.stringify(input)),seen=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const at=path=>path.reduce((o,k)=>{if(o===null||typeof o!=="object"||!Object.hasOwn(o,k))throw Error("Missing path "+JSON.stringify(path));return o[k];},obj);
 for(const order of delta.key_orders){
  const value=at(order.path),expected=inverse?order.after:order.before;
  if(Array.isArray(value)||!same(Object.keys(value),expected))throw Error("Initial key order mismatch "+JSON.stringify(order.path));
 }
 const ops=inverse?[...delta.operations].reverse():delta.operations;
 for(let n=0;n<ops.length;n++){
  const op=ops[n],path=op.path;
  if(path.length===0)throw Error("Root replacement is not in this derivative schema");
  const parent=at(path.slice(0,-1)),key=path[path.length-1];
  const expectedPresent=inverse?op.after_present:op.before_present,expected=inverse?op.after:op.before;
  const nextPresent=inverse?op.before_present:op.after_present,next=inverse?op.before:op.after;
  if(Array.isArray(parent))throw Error("Array-slot operation is not in this derivative");
  if(Object.hasOwn(parent,key)!==expectedPresent||(expectedPresent&&!same(parent[key],expected)))throw Error("Operand mismatch "+JSON.stringify(path));
  if(nextPresent)parent[key]=JSON.parse(JSON.stringify(next));else delete parent[key];
  seen.push({index:inverse?delta.operations.length-1-n:n,path,status:"PASS"});
 }
 for(const order of delta.key_orders){
  const value=at(order.path),expected=inverse?order.before:order.after;
  if(Object.keys(value).length!==expected.length||expected.some(k=>!Object.hasOwn(value,k))||new Set(expected).size!==expected.length)throw Error("Final key set mismatch "+JSON.stringify(order.path));
  const copy={};for(const key of expected)copy[key]=value[key];
  if(order.path.length===0){for(const key of Object.keys(obj))delete obj[key];Object.assign(obj,copy);}
  else{const parent=at(order.path.slice(0,-1));parent[order.path[order.path.length-1]]=copy;}
 }
 return {document:obj,operations:seen};
}
