function makeDerivedSource(parent, edits, H, derive) {
  const applied = [];
  let value = parent;
  for (const [from,to] of edits) {
    if (from === to) continue;
    const count = value.split(from).length - 1;
    if (count === 0) throw Error("Missing exact source anchor: " + from);
    applied.push({from,to,count});
    value = value.split(from).join(to);
  }
  const result = derive(parent, applied, H);
  if (result.source !== value) throw Error("Derivative mismatch");
  return result;
}
