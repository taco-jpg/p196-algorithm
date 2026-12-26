export function validateJointProtectionUnion(input) {
  const root="/workspace/scratch/41adaf5a294f", protections={}, imports={}, errors=[];let checks=0;
  const need=(v,m)=>{checks++;if(!v)errors.push(m);};
  const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const add=map=>{for(const [name,pin] of Object.entries(map)){const path=name.startsWith("/")?name:root+"/"+name;need(path.startsWith(root+"/")&&!path.split("/").includes("..")&&!path.includes("\\")&&/^[0-9a-f]{64}$/.test(pin),"valid protected input "+path);need(!(path in protections)||protections[path]===pin,"consistent protected input "+path);protections[path]=pin;}};
  for(const group of ["z","route","cutoff"]){
    const {primary,invocation,compile}=input.proofs[group];
    need(primary.status==="PASS"&&invocation.status==="PASS"&&compile.status==="COMPILER_SUCCESS","accepted original evidence "+group);
    need(primary.protected_file_count===Object.keys(primary.protected_inputs).length,"primary protection count "+group);
    need(canon(invocation.protected_before)===canon(invocation.protected_after),"original invocation protections unchanged "+group);
    need(compile.protected_inputs_unchanged===true&&canon(compile.protected_inputs_before)===canon(compile.protected_inputs_after),"original compile protections unchanged "+group);
    add(primary.protected_inputs);add(invocation.protected_before);add(compile.protected_inputs_before);
    const row=primary.modules[0], pairs={...primary.accepted_module_pins,[row.module]:{source:row.source_sha256,object:row.object_sha256}};
    for(const [module,pair]of Object.entries(pairs)){need(!(module in imports)||canon(imports[module])===canon(pair),"consistent accepted module "+module);imports[module]=pair;}
    if(group==="cutoff"){need(primary.original_interrupted_attempt_classification==="UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED"&&primary.original_interrupted_receipt_relabelled===false&&Object.keys(primary.original_interruption_inputs).length===16,"exact Cutoff interrupted history preserved");add(primary.original_interruption_inputs);}
  }
  for(const row of input.inventory.modules){need(canon(imports[row.module])===canon({source:row.source_sha256,object:row.object_sha256}),"actual accepted source/object "+row.module);add({[row.source]:row.source_sha256,[row.object]:row.object_sha256});}
  need(Object.keys(imports).length===82&&input.inventory.modules.length===82,"82 accepted imports");
  for(const row of input.base.destinations)add({[row.path]:row.sha256});
  for(const[group,records]of Object.entries(input.binding.groups))for(const[key,row]of Object.entries(records)){
    const suffix=["primary","official","invocation","compile"].includes(key)?".json":key==="audit_query"?".lean.txt":".log";
    add({[root+"/profile_strengthened_witness/first_compile/actual_dependency_evidence/"+group+"/"+key+suffix]:row.sha256});
  }
  for(const row of input.extra_retained_inputs){need(row.exact===true,"original extra protected file hash and size "+row.path);add({[row.path]:row.sha256});}
  const actual=Object.fromEntries(input.inputs.protected_files.map(r=>[r.path,r.sha256]));
  const restored=Object.fromEntries(input.requirements.destinations.map(r=>[r.path,r.sha256]));
  need(Object.keys(actual).length===input.inputs.protected_files.length,"unique compile protections");
  need(Object.keys(restored).length===input.requirements.destinations.length,"unique restored destinations");
  need(canon(protections)===canon(actual),"exact accepted/base/compile/interruption/evidence protection union");
  need(canon(actual)===canon(restored),"exact restored compile protection union");
  need(Object.keys(protections).length===1253&&input.requirements.required_paths===1253,"1253 required protected paths");
  need(Object.keys(input.requirements.contents).length===725&&input.requirements.distinct_payloads===725,"725 distinct payloads");
  for(const[key,value]of Object.entries(input.base.contents))need(canon(value)===canon(input.requirements.contents[key]),"original locator preserved "+key);
  for(const row of input.requirements.destinations){const content=input.requirements.contents[row.content_key];need(content&&content.sha256===row.sha256&&row.sha256===row.content_key&&content.bytes===row.bytes&&Number.isInteger(row.bytes),"exact restore binding "+row.path);}
  need(input.inputs.dependency_count===82&&input.inputs.complete_closure_count===83&&input.inputs.new_target_compile_executed===false,"pending target compile boundary");
  need(input.requirements.new_target_object_in_inputs===false,"target object absent");
  return{schema:"p196-joint-actual-protection-union-review-v1",status:errors.length?"FAIL":"PASS",checks,errors,accepted_imports:Object.keys(imports).length,complete_target_closure:83,protected_paths:Object.keys(protections).length,distinct_payloads:Object.keys(input.requirements.contents).length,original_locators:Object.keys(input.base.contents).length,cutoff_interruption_inputs:16,compiler_calls:0,checker_calls:0,old_proof_replays:0,protected_inputs:protections,accepted_module_pins:imports};
}
