"use strict";
function verifyScalarVerifierControlJoin(input,H){
 const {control,source,root,controlText}=input,checks=[],eq=(a,b)=>H.canon(a)===H.canon(b);
 const check=(id,pass)=>checks.push({id,pass:pass===true});
 check("exact_genuine_current_control_identity",H.fingerprint(controlText).sha256==="b23f958a40176a4f9f8fa279e1628991234813d26736e58608f64004b8b0121e");
 check("current_control_candidate_and_status",control.status==="PASS_EIGHTEENTH_CASE_SCALAR_PROJECTION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&control.candidate.commit==="0d106300ef46d21ea0a2ca0413605beab671b2e2");
 check("same59_one_target_scope",eq(control.approved_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 check("exact_current_source_and_root_authorities",control.current_source_authority.candidate===source.candidate.commit&&control.current_source_authority.genuine_review==="ff9289c85543b7c981d1df0e3806e03d834065e9"&&control.current_source_authority.root_authentication==="c6d9a34677281d485aa4c463891a9e193bb87335"&&eq(root.candidate,source.candidate));
 check("same_source_and_audit_identity",control.source.sha256===source.source.sha256&&control.source.bytes===source.source.bytes&&control.audit.sha256===source.audit.sha256&&control.audit.bytes===source.audit.bytes);
 check("same_complete_types_and_telescope",control.complete_source_type===source.complete_source_type&&control.complete_literal_audit_type===source.complete_literal_audit_type&&control.public_telescope===source.public_telescope&&control.original_binders===17&&control.original_premises===14&&control.conclusion_implications===5);
 check("inactive_controls_are_not_native_acceptance",control.control_approval===true&&control.native_acceptance===null&&control.compiled===false&&control.new_object===null&&control.activation_performed===false);
 const failed=checks.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_LATER_CURRENT_CONTROL_BINDING":"PASS_LATER_CURRENT_CONTROL_BINDING",check_count:checks.length,failed,checks,scope:"Later inactive control evidence only; no verifier, decoder, native or original execution."};
}