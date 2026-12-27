function restoreRollingPairFocusedDelta(previousRaw,deltaRaw){
  const s=JSON.parse(previousRaw),d=JSON.parse(deltaRaw);
  if(s.schema!=="sparse-rolling16-focused385-length-three-Horn-frontier-v1"||d.schema!=="sparse-rolling16-focused385-length-three-Horn-append-checkpoint-v1")throw Error("Wrong third-profile checkpoint");
  for(const k of ["queue","parent","parentEdge","implications","forced","forceParent","forceEdge"]){
    if(s[k].length!==d.baseLengths[k])throw Error("Checkpoint base length mismatch "+k);
    for(const value of d.append[k])s[k].push(value);
  }
  Object.assign(s,d.header);
  return JSON.stringify(s)+"\n";
}