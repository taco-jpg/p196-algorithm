function metadataDifferences(before,after,path=[]) {
 const out=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const atom=x=>x===null||typeof x!=="object"||Array.isArray(x);
 if(same(before,after))return out;
 if(atom(before)||atom(after)){return [{path,operation:"replace",before,after}];}
 for(const key of Object.keys(before)){
   if(!Object.prototype.hasOwnProperty.call(after,key))out.push({path:[...path,key],operation:"remove",before:before[key]});
   else out.push(...metadataDifferences(before[key],after[key],[...path,key]));
 }
 for(const key of Object.keys(after)){
   if(!Object.prototype.hasOwnProperty.call(before,key))out.push({path:[...path,key],operation:"add",after:after[key]});
 }
 return out;
}
function applyMetadataOperations(value,operations,inverse=false) {
 let out=JSON.parse(JSON.stringify(value));
 const list=inverse?[...operations].reverse():operations;
 for(const op of list){
  const keys=op.path, operation=inverse?({add:"remove",remove:"add",replace:"replace"}[op.operation]):op.operation;
  const replacement=inverse?op.before:op.after;
  if(keys.length===0){if(operation==="remove")throw new Error("Cannot remove root");out=JSON.parse(JSON.stringify(replacement));continue;}
  let node=out;for(const key of keys.slice(0,-1))node=node[key];
  const last=keys[keys.length-1];
  if(operation==="remove")delete node[last];else node[last]=JSON.parse(JSON.stringify(replacement));
 }
 return out;
}
function makeMetadataInverse(beforeText,afterText,fingerprint){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText);
 const operations=metadataDifferences(before,after);
 const forward=applyMetadataOperations(before,operations),backward=applyMetadataOperations(after,operations,true);
 function ordered(value,shape){
  if(shape===null||typeof shape!=="object"||Array.isArray(shape))return value;
  return Object.fromEntries(Object.keys(shape).map(k=>[k,ordered(value[k],shape[k])]));
 }
 const forwardText=JSON.stringify(ordered(forward,after),null,2)+"\n";
 const inverseText=JSON.stringify(ordered(backward,before),null,2)+"\n";
 if(forwardText!==afterText||inverseText!==beforeText)throw new Error("Non-exact complete JSON inverse");
 return {before:fingerprint(beforeText),after:fingerprint(afterText),operations,
   before_key_order:before,after_key_order:after,whole_forward_exact:true,whole_inverse_exact:true};
}