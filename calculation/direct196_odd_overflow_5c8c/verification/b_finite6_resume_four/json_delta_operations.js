function jsonOperations(before,after,path=[]) {
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(equal(before,after))return [];
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 if(Array.isArray(before)&&Array.isArray(after)){
  const out=[],shared=Math.min(before.length,after.length);
  for(let i=0;i<shared;i++)out.push(...jsonOperations(before[i],after[i],path.concat(i)));
  for(let i=before.length-1;i>=after.length;i--)out.push({op:"remove",path:path.concat(i),before:before[i]});
  for(let i=before.length;i<after.length;i++)out.push({op:"add",path:path.concat(i),after:after[i]});
  return out;
 }
 if(object(before)&&object(after)){
  const out=[],keys=Object.keys(before);
  for(const key of Object.keys(before)){
   if(!Object.prototype.hasOwnProperty.call(after,key)){
    const index=keys.indexOf(key);out.push({op:"remove",path:path.concat(key),before:before[key],key_index:index});keys.splice(index,1);
   }else out.push(...jsonOperations(before[key],after[key],path.concat(key)));
  }
  for(const key of Object.keys(after))if(!Object.prototype.hasOwnProperty.call(before,key)){
   out.push({op:"add",path:path.concat(key),after:after[key],key_index:keys.length});keys.push(key);
  }
  if(!equal(keys,Object.keys(after)))out.push({op:"reorder",path,before:keys,after:Object.keys(after)});
  return out;
 }
 return [{op:"replace",path,before,after}];
}
function applyJsonOperations(original,operations,inverse=false) {
 let value=JSON.parse(JSON.stringify(original));
 const clone=x=>JSON.parse(JSON.stringify(x));
 for(const record of inverse?[...operations].reverse():operations){
  const op=inverse?({add:"remove",remove:"add",replace:"replace",reorder:"reorder"}[record.op]):record.op;
  const before=inverse?record.after:record.before,after=inverse?record.before:record.after;
  if(op==="reorder"){
   let owner=value;for(const key of record.path)owner=owner[key];
   if(JSON.stringify(Object.keys(owner))!==JSON.stringify(before))throw Error("JSON key order before");
   const saved={...owner};for(const key of Object.keys(owner))delete owner[key];
   for(const key of after)owner[key]=saved[key];
   continue;
  }
  if(!record.path.length){
   if(op!=="replace"||JSON.stringify(value)!==JSON.stringify(before))throw Error("JSON root before");
   value=clone(after);continue;
  }
  let owner=value;for(const key of record.path.slice(0,-1))owner=owner[key];
  const key=record.path[record.path.length-1],has=Object.prototype.hasOwnProperty.call(owner,key);
  if(op!=="add"&&(!has||JSON.stringify(owner[key])!==JSON.stringify(before)))throw Error("JSON actual before "+record.path.join("/"));
  if(op==="replace")owner[key]=clone(after);
  else if(op==="remove"){if(Array.isArray(owner))owner.splice(key,1);else delete owner[key];}
  else if(Array.isArray(owner)){
   if(key!==owner.length)throw Error("JSON array append expected");
   owner.push(clone(after));
  }else{
   if(has)throw Error("JSON add existing key");
   const entries=Object.entries(owner);entries.splice(record.key_index,0,[key,clone(after)]);
   for(const old of Object.keys(owner))delete owner[old];for(const[k,v]of entries)owner[k]=v;
  }
 }
 return value;
}
