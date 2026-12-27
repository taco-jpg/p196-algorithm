"use strict";
function verifyCase59CurrentControlJoin(files,H){
 const review=JSON.parse(files["case59_current_review/INDEPENDENT_CONTROL_REVIEW.json"]),pins=JSON.parse(files["original59/gate_pins.json"]),requirements=JSON.parse(files["original59/CONTROL_REVIEW_REQUIREMENTS.json"]),records=[];
 const ck=(id,pass)=>records.push({id,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),p=H.fingerprint(files["case59_current_review/INDEPENDENT_CONTROL_REVIEW.json"]);
 ck("whole_actual_genuine_review",p.bytes===776320&&p.sha256==="30c0ec9c77738fce29a5c4eaa761fed85faa3fb38ac05fef23558aba9673f450"&&p.git_blob_sha1==="118353e39aba80e90bdc4cf037a5eb579b57d992");
 ck("actual_genuine_review_status",review.schema===1&&review.status==="PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE");
 ck("same_unchanged_prepared_Case_candidate",review.candidate.commit==="37d2becedd6edf10264de8d01178f8a08c0bff0a"&&review.candidate.packet_tree==="f797a8e07a9e52def5eb61b5f80e5f8712f76a30"&&review.candidate.files===3644);
 ck("same59_one_one_three_scope",same(review.approved_scope,pins.new_scope)&&same(review.approved_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("same_fixed_limits",same(review.approved_limits,pins.limits));
 ck("same_ten_code_hashes",same(review.approved_code_sha256,requirements.approved_code_sha256)&&Object.keys(review.approved_code_sha256).length===10);
 ck("same3642_immutable_approval_hashes",same(review.approved_immutable_input_sha256,Object.fromEntries(Object.entries(pins.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json")))&&Object.keys(review.approved_immutable_input_sha256).length===3642);
 ck("same_workflow_hash",review.approved_workflow_sha256===pins.files["WORKFLOW.yml"]);
 ck("same_input_handoff_hash",review.approved_input_handoff_sha256===pins.files["ACCEPTED59_HANDOFF.json"]);
 ck("control_review_does_not_admit_a_native_object",review.native_acceptance===false&&review.new_object===null&&review.activation_performed===false);
 ck("preserved_disabled_candidate",pins.enabled===false);
 return {schema:1,status:records.every(r=>r.pass)?"PASS_BOUND_ACTUAL_CASE59_CONTROL_RECEIPT":"FAIL_BOUND_ACTUAL_CASE59_CONTROL_RECEIPT",check_count:records.length,failed:records.filter(r=>!r.pass).length,records,qualification:"This joins the genuine inactive Case59 review to the preserved candidate. It is not Case native admission and does not execute the old independent or author suites."};
}
