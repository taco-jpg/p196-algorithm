function build(I) {
  if (I.schema !== "root370-full15-two-scalar-proof-repair-input-v1") throw Error("schema");
  let s = I.original.source;
  const replacements = [];
  for (const fix of I.fixes) {
    const marker = "private theorem " + fix.name + "\n";
    const start = s.indexOf(marker);
    if (start < 0 || s.indexOf(marker, start + marker.length) >= 0) throw Error("unique private theorem");
    const proofStart = s.indexOf(":= by\n", start) + 6;
    const next = s.indexOf("\nprivate theorem ", proofStart);
    if (proofStart < 6 || next < 0) throw Error("declaration boundary");
    const before = s.slice(proofStart, next);
    if (before.trim() !== "omega") throw Error("selected old body");
    const after = "\n" + fix.body + "\n";
    replacements.push({name:fix.name,start:proofStart,before,after});
    s = s.slice(0,proofStart) + after + s.slice(next);
  }
  let inverse = s;
  for (const r of [...replacements].reverse()) {
    if (inverse.slice(r.start,r.start+r.after.length) !== r.after) throw Error("inverse before");
    inverse = inverse.slice(0,r.start)+r.before+inverse.slice(r.start+r.after.length);
  }
  if (inverse !== I.original.source) throw Error("inverse mismatch");
  return {source:s,audit:I.original.audit,delta:{schema:"root370-full15-two-private-body-inverse-v1",replacements,forwardExact:true,inverseExact:true,allOtherBytesUnchanged:true}};
}
