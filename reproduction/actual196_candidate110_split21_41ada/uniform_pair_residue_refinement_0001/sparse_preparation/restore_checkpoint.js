function restoreSparseAppendCheckpoint(previous, checkpoint, pinText) {
  const fields = ["queue","parent","parentEdge","implications","forced","forceParent","forceEdge"];
  const raw = value => JSON.stringify(value) + "\n";
  const eq = (a,b) => a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob;
  if (checkpoint.schema !== "sparse-uniform-Horn-checkpoint-envelope-v1") throw Error("Wrong envelope");
  if (previous === null) {
    if (checkpoint.previousLogicalState !== null) throw Error("Missing previous state");
  } else if (!eq(pinText(raw(previous)), checkpoint.previousLogicalState)) throw Error("Previous state identity mismatch");
  const d = checkpoint.delta;
  if (d.schema !== "sparse-uniform-Horn-append-checkpoint-v1") throw Error("Wrong delta");
  const result = {...d.header};
  for (const k of fields) {
    const old = previous === null ? [] : previous[k];
    if (!Array.isArray(old) || old.length !== d.baseLengths[k] || !Array.isArray(d.append[k])) throw Error("Wrong ordered array base: " + k);
    result[k] = old.concat(d.append[k]);
  }
  if (!eq(pinText(raw(result)), checkpoint.logicalStateIdentity)) throw Error("Completed state identity mismatch");
  return result;
}