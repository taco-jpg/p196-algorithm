function replayGapBadCurrent24Delta(delta,before,after,H) {
  if (JSON.stringify(H(before)) !== JSON.stringify(delta.before_identity)
      || JSON.stringify(H(after)) !== JSON.stringify(delta.after_identity))
    throw Error("exact delta endpoint identity");
  let forward=before;
  for (const e of delta.edits) {
    if (forward.split(e.old).length !== 2) throw Error("nonunique forward span: "+e.label);
    forward=forward.replace(e.old,e.new);
  }
  if (forward !== after) throw Error("forward reconstruction differs");
  let inverse=after;
  for (const e of [...delta.edits].reverse()) {
    if (inverse.split(e.new).length !== 2) throw Error("nonunique inverse span: "+e.label);
    inverse=inverse.replace(e.new,e.old);
  }
  if (inverse !== before) throw Error("inverse reconstruction differs");
  return {status:"PASS",spans:delta.edits.length,forward_exact:true,inverse_exact:true,
    before_identity:H(before),after_identity:H(after),native_processes:0};
}
