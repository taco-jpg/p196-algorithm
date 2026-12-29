function rebuild235Source(files) {
  let body=files["history/INITIAL_SOURCE_PREFREEZE.lean.txt"];
  const delta=JSON.parse(files["history/AUTHOR_PREFREEZE_PROOF_DELTA.json"]);
  for(const group of delta.groups) {
    if(body.split(group.before).length!==2)throw Error("Ambiguous source235 forward site "+group.name);
    body=body.replace(group.before,group.after);
  }
  return body;
}
