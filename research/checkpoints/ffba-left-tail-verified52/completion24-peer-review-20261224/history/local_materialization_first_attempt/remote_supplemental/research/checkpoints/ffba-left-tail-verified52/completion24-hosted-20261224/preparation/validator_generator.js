function validator24(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing23 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted337ControllerPins"),om=load("completion23Manifest"),oc=load("completion23Candidate");
 for(const[a,v]of[
 ["completion23","completion24"],["accepted337","accepted352"],["core337","core352"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==337','len(core["pairs"])==352'],
 ["b2fa6bff658023f511cccaff90cc4e2a86923f4dd42e8b30ecaef7d7d8885a55","f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b"],
 [op.parser_relative,p.parser_relative],
 ["17813351885","17814918344"],["198315132","213179101"],["d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5","9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":337','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":352'],
 [op.core_sha256,p.core_sha256],["completion22_original_bindings_sha256","completion23_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion22 artifact","Download the original partially successful completion23 artifact"]
 ])rep(a,v);
 return s;
}
