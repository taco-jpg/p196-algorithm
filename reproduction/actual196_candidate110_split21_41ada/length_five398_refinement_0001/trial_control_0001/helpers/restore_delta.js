function restoreLengthFive398Delta(previousRaw,deltaRaw){
  const s=JSON.parse(previousRaw),d=JSON.parse(deltaRaw);
  if(s.schema!=="sparse-length-five398-tuple-Horn-frontier-v1"||d.schema!=="sparse-length-five398-tuple-Horn-append-checkpoint-v1")throw Error("Wrong currentLengthFive398 tuple checkpoint");
  for(const k of ["queue","parent","parentEdge","implications","forced","forceParent","forceEdge"]){
    if(s[k].length!==d.baseLengths[k])throw Error("Checkpoint base length mismatch "+k);
    for(const value of d.append[k])s[k].push(value);
  }
  Object.assign(s,d.header);
  return JSON.stringify(s)+"\n";
}