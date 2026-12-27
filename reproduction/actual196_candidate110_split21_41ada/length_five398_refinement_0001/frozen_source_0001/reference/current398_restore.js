function restoreNineAlias398Delta(previousRaw,deltaRaw){
  const s=JSON.parse(previousRaw),d=JSON.parse(deltaRaw);
  if(s.schema!=="sparse-nine-alias398-tuple-length-three-Horn-frontier-v1"||d.schema!=="sparse-nine-alias398-tuple-length-three-Horn-append-checkpoint-v1")throw Error("Wrong current398 tuple checkpoint");
  for(const k of ["queue","parent","parentEdge","implications","forced","forceParent","forceEdge"]){
    if(s[k].length!==d.baseLengths[k])throw Error("Checkpoint base length mismatch "+k);
    for(const value of d.append[k])s[k].push(value);
  }
  Object.assign(s,d.header);
  return JSON.stringify(s)+"\n";
}