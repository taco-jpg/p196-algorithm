function validator26(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing25 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted364ControllerPins"),om=load("completion25Manifest"),oc=load("completion25Candidate");
 for(const[a,v]of[
 ["completion25","completion26"],["accepted364","accepted380"],["core364","core380"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==364','len(core["pairs"])==380'],
 ["95b5af53bec0a9e5c9740256abec85649922f9610d514a4e813adc37656e196a","4ee7b304f1bf6d5a0651e22963a1ce995709fff1eeb2a70ff0a06e1d21482fc5"],
 [op.parser_relative,p.parser_relative],
 ["17816883640","17820976277"],["226564757","249564181"],["0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4","a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":364','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":380'],
 [op.core_sha256,p.core_sha256],["completion24_original_bindings_sha256","completion25_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion24 artifact","Download the original partially successful completion25 artifact"]
 ])rep(a,v);
 return s;
}
