function leafDifferences(before,after,path=[]) {
 if(JSON.stringify(before)===JSON.stringify(after))return [];
 const a=before!==null&&typeof before==="object",b=after!==null&&typeof after==="object";
 if(!a||!b||Array.isArray(before)!==Array.isArray(after))return [{path,operation:"replace",before,after}];
 if(Array.isArray(before)){
  if(before.length!==after.length)throw Error("Array length change outside count amendment");
  return before.flatMap((v,i)=>leafDifferences(v,after[i],[...path,i]));
 }
 const out=[];
 for(const k of Object.keys(before)){
  if(!Object.prototype.hasOwnProperty.call(after,k))out.push({path:[...path,k],operation:"remove",before:before[k]});
  else out.push(...leafDifferences(before[k],after[k],[...path,k]));
 }
 for(const k of Object.keys(after))if(!Object.prototype.hasOwnProperty.call(before,k))out.push({path:[...path,k],operation:"add",after:after[k]});
 return out;
}
function applyLeafChanges(text,operations,inverse=false){
 let value=JSON.parse(text);
 for(const op of inverse?[...operations].reverse():operations){
  const action=inverse?({add:"remove",remove:"add",replace:"replace"}[op.operation]):op.operation;
  const replacement=inverse?op.before:op.after;
  if(!op.path.length){value=JSON.parse(JSON.stringify(replacement));continue;}
  let parent=value;for(const key of op.path.slice(0,-1))parent=parent[key];
  const key=op.path[op.path.length-1];
  if(action==="remove")delete parent[key];else parent[key]=JSON.parse(JSON.stringify(replacement));
 }
 return JSON.stringify(value,null,2)+"\n";
}
return {leafDifferences,applyLeafChanges};