function deriveLiteralSource(parent, operations, H) {
  let source = parent;
  const edits = [];
  if (operations.length > 200) throw Error("Bounded source-operation count");
  for (const op of operations) {
    if (typeof op.from !== "string" || op.from.length === 0 || typeof op.to !== "string") throw Error("Nonempty source anchor required");
    const positions = [];
    for (let p = 0; p <= source.length - op.from.length;) {
      const found = source.indexOf(op.from, p);
      if (found < 0) break;
      positions.push(found);
      if (positions.length > 4096) throw Error("Bounded literal occurrences");
      p = found + op.from.length;
    }
    if (positions.length !== op.count) throw Error("Exact occurrence count: " + positions.length + " expected " + op.count);
    const previous = source;
    source = source.split(op.from).join(op.to);
    if (source.length > 4000000) throw Error("Bounded source text");
    const outputPositions = positions.map((position, index) => position + index * (op.to.length - op.from.length));
    edits.push({from:op.from,to:op.to,count:op.count,positions_in_input:positions,
      positions_in_output:outputPositions,input_sha256:H(previous).sha256,output_sha256:H(source).sha256});
  }
  let inverse = source;
  for (const edit of edits.slice().reverse()) {
    for (const position of edit.positions_in_output.slice().reverse()) {
      if (inverse.slice(position, position + edit.to.length) !== edit.to) throw Error("Inverse source anchor mismatch");
      inverse = inverse.slice(0,position) + edit.from + inverse.slice(position + edit.to.length);
    }
  }
  if (inverse !== parent) throw Error("Complete inverse mismatch");
  return {source,derivation:{parent_sha256:H(parent).sha256,parent_bytes:H(parent).bytes,
    output_sha256:H(source).sha256,output_bytes:H(source).bytes,operations:edits,
    operation_count:edits.length,replacement_count:edits.reduce((n,e)=>n+e.count,0),
    forward_exact:true,inverse_exact:true,subject_calls:0}};
}