function validator29(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing27 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted417ControllerPins"),om=load("completion28Manifest"),oc=load("completion28Candidate");
 for(const[a,v]of[
 ["completion28","completion29"],["accepted417","accepted426"],["core417","core426"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==417','len(core["pairs"])==426'],
 ["cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020","5815748d5b993e27c7adde5eb7d1d8184df7f61c49a7ee98743dc9ced9775810"],
 [op.parser_relative,p.parser_relative],
 ["17825720970","17829385052"],["302139741","318175091"],["23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4","224badd4a773be611bf7d0df5fcad23995c3bfc94427053f8ea0077ca59a2458"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":417','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":426'],
 [op.core_sha256,p.core_sha256],["completion27_original_bindings_sha256","completion28_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion27 artifact","Download the original partially successful completion28 artifact"]
 ])rep(a,v);
 return s;
}
