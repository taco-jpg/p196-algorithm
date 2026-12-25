function validator25(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing24 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted352ControllerPins"),om=load("completion24Manifest"),oc=load("completion24Candidate");
 for(const[a,v]of[
 ["completion24","completion25"],["accepted352","accepted364"],["core352","core364"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==352','len(core["pairs"])==364'],
 ["f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b","95b5af53bec0a9e5c9740256abec85649922f9610d514a4e813adc37656e196a"],
 [op.parser_relative,p.parser_relative],
 ["17814918344","17816883640"],["213179101","226564757"],["9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57","0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":352','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":364'],
 [op.core_sha256,p.core_sha256],["completion23_original_bindings_sha256","completion24_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion23 artifact","Download the original partially successful completion24 artifact"]
 ])rep(a,v);
 return s;
}
