function finalizeSuffixInput(sourcePart, context) {
  if(!context.spec.root_admission||context.spec.status!=="READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX1")
    throw Error("Cannot finalize suffix input without genuine Root prefix admission");
  const P=pinText,J=v=>JSON.stringify(v,null,2)+"\n";
  const old=JSON.parse(sourcePart.files["ACCEPTED_CONTEXTS.json"]);
  const input={...sourcePart.input,status:"READY_WITH_3_REVIEWED_SOURCES_AND_4_EXACT_ACCEPTED_IMPORTS",
    dependencies:{...old.dependencies,...context.spec.dependencies},
    accepted_prefix:{spec_file:"ACCEPTED_PREFIX.json",spec:P(context.raw)}};
  const files={...sourcePart.files};
  delete files["input.pending.json"];
  files["input.json"]=J(input);
  files["ACCEPTED_PREFIX.json"]=context.raw;
  for(const [path,raw]of Object.entries(context.files)) {
    if(path in files&&files[path]!==raw)throw Error("Original evidence path collision "+path);
    files[path]=raw;
  }
  files["accepted-source-reference/"+context.module.module.replaceAll(".","/")+".lean.txt"]=
    context.files["original-physical4-r2/actual/r91-mirrored-physical-four-run/work/"+context.module.module.replaceAll(".","/")+".lean"];
  return{...sourcePart,files,input};
}