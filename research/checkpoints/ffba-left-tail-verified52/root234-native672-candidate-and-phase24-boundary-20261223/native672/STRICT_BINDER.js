function bindStrict672(template, bindings) {
  const edits = [
    ['E.candidate==="0000000000000000000000000000000000000000"', 'E.candidate==="' + bindings.candidate + '"'],
    ['H.id(x.planText).git_blob==="0000000000000000000000000000000000000000"', 'H.id(x.planText).git_blob==="' + bindings.plan + '"'],
    ['E.run===0', 'E.run===' + bindings.run],
    ['E.job===0', 'E.job===' + bindings.job]
  ];
  let actual=template;
  for (const [before,after] of edits) {
    if (actual.split(before).length!==2) throw Error("slot is not unique: "+before);
    actual=actual.replace(before,after);
  }
  let inverse=actual;
  for (const [before,after] of edits.slice().reverse()) {
    if (inverse.split(after).length!==2) throw Error("actual slot is not unique: "+after);
    inverse=inverse.replace(after,before);
  }
  if(inverse!==template)throw Error("four-slot inverse mismatch");
  return {actual,edits,inverse_exact:true};
}
