function reconstructSuffixAuthorPythonInput(currentFiles, baselineFiles, prepared) {
 const old=JSON.parse(currentFiles["ACCEPTED_CONTEXTS.json"]),prefix=JSON.parse(currentFiles["ACCEPTED_PREFIX.json"]),auth=JSON.parse(currentFiles["SOURCE_AUTHORITIES.json"]);
 const needed=new Set(["input.json","ACCEPTED_CONTEXTS.json","ACCEPTED_PREFIX.json","SOURCE_AUTHORITIES.json"]);
 for(const item of auth.modules){for(const name of [item.packet_file,item.source_file,item.audit_file,item.metadata_file])needed.add(name);for(const review of item.reviews)needed.add(review.file)}
 for(const name of Object.keys(old.evidence))needed.add(name);
 for(const name of Object.keys(prefix.evidence))needed.add(name);
 needed.add(prefix.root_admission.file);
 const python=Object.fromEntries(Object.entries(currentFiles).filter(([path])=>!path.includes("/")&&path.endsWith(".py")));
 return{python,baseline_python:Object.fromEntries(Object.keys(python).filter(path=>path in baselineFiles).map(path=>[path,baselineFiles[path]])),
 allowed_function_changes:{"prepare_physical_four.py":["main"],"physical_four_gate.py":["main"],"source_authority_binding.py":["expected_audit","validate_sources"]},
 validation_files:Object.fromEntries([...needed].map(path=>{if(typeof currentFiles[path]!=="string")throw Error("Required current data file absent "+path);return[path,currentFiles[path]]})),
 old_source_bodies:Object.fromEntries(old.semantic_order.map(name=>[name,currentFiles["accepted-source-reference/"+name.replaceAll(".","/")+".lean.txt"]])),
 prefix_source_bodies:Object.fromEntries(prefix.prefix_order.map(name=>[name,currentFiles["accepted-source-reference/"+name.replaceAll(".","/")+".lean.txt"]])),
 model:Object.fromEntries(Object.entries(prepared).filter(([key])=>key!=="bodies"))};
}
