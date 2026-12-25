function validator27(old,inputCount,intakeCount,m,p){
 let s=old;const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing26 validator "+a);s=s.split(a).join(String(v));};
 const op=load("accepted380ControllerPins"),om=load("completion26Manifest"),oc=load("completion26Candidate");
 for(const[a,v]of[
 ["completion26","completion27"],["accepted380","accepted394"],["core380","core394"],
 ["=="+oc.review.required_inputs,"=="+inputCount],["len(targets)=="+om.new_module_count,"len(targets)=="+m.new_module_count],["for r in targets)=="+om.endpoint_audit_count,"for r in targets)=="+m.endpoint_audit_count],
 ['len(core["pairs"])==380','len(core["pairs"])==394'],
 ["4ee7b304f1bf6d5a0651e22963a1ce995709fff1eeb2a70ff0a06e1d21482fc5","7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a"],
 [op.parser_relative,p.parser_relative],
 ["17820976277","17822782833"],["249564181","275462570"],["a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c","7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0"],
 ["len(intake_rows)=="+oc.review.bound_intake_files,"len(intake_rows)=="+intakeCount],['"intake_files":'+oc.review.bound_intake_files,'"intake_files":'+intakeCount],
 ['"new_modules":'+om.new_module_count+',"endpoints":'+om.endpoint_audit_count+',"accepted_pairs":380','"new_modules":'+m.new_module_count+',"endpoints":'+m.endpoint_audit_count+',"accepted_pairs":394'],
 [op.core_sha256,p.core_sha256],["completion25_original_bindings_sha256","completion26_original_bindings_sha256"],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["Download the original partially successful completion25 artifact","Download the original partially successful completion26 artifact"]
 ])rep(a,v);
 return s;
}
