function baseRenameText(raw,mappings) {
  for(const [before,after] of mappings)raw=raw.split(before).join(after);
  return raw;
}
function baseRenameValue(value,mappings) {
  if(typeof value==="string")return baseRenameText(value,mappings);
  if(Array.isArray(value))return value.map(v=>baseRenameValue(v,mappings));
  if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[baseRenameText(k,mappings),baseRenameValue(v,mappings)]));
  return value;
}
function replaceProgramLiteral(state,path,before,after,requiredCount) {
  if(before===after)return;
  const old=state.programs[path],count=old.split(before).length-1;
  if(requiredCount!==undefined&&count!==requiredCount)throw Error(path+": expected "+requiredCount+" occurrences, got "+count+" for "+before);
  if(count===0)throw Error(path+": literal absent: "+before);
  state.operations[path].push({before,after,count});
  state.programs[path]=old.split(before).join(after);
}
