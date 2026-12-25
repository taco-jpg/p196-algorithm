function validator28(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing27 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted394ControllerPins"),om=load("completion27Manifest"),oc=load("completion27Candidate");
 for(const[a,v]of[
 ["completion27","completion28"],["accepted394","accepted417"],["core394","core417"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==394','len(core["pairs"])==417'],
 ["7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a","cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020"],
 [op.parser_relative,p.parser_relative],
 ["17822782833","17825720970"],["275462570","302139741"],["7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0","23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":394','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":417'],
 [op.core_sha256,p.core_sha256],["completion26_original_bindings_sha256","completion27_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion26 artifact","Download the original partially successful completion27 artifact"]
 ])rep(a,v);
 return s;
}
