function applyControllerGroups(raw,groups,direction){
 const inverse=direction==="inverse";
 for(const row of inverse?[...groups].reverse():groups){
  const before=inverse?row.after:row.before,after=inverse?row.before:row.after;
  if(raw.split(before).length-1!==row.occurrences)throw Error("Exact controller group multiplicity changed:"+row.name);
  raw=raw.split(before).join(after);
 }
 return raw;
}
