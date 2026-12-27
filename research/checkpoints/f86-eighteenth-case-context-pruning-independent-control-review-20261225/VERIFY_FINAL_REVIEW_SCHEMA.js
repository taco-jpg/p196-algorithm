"use strict";
function verifyFinalContextPruningReview(m,F,rows,H){
const r=[],c=(id,x)=>r.push({id,pass:x===true}),eq=(a,b)=>H.canon(a)===H.canon(b);
const p=JSON.parse(F["gate_pins.json"]),q=JSON.parse(F["CONTROL_REVIEW_REQUIREMENTS.json"]),s=JSON.parse(F["current_source_review/INDEPENDENT_SOURCE_REVIEW.json"]);
c("schema",m.schema===1);c("status",m.status===q.required_status);
c("candidate",m.candidate.commit==="8766dcbf63d17898acc6bef13479d059ccddef5b");
c("scope",eq(m.approved_scope,q.approved_scope));c("limits",eq(m.approved_limits,q.limits));
c("code11",eq(m.approved_code_sha256,q.approved_code_sha256)&&Object.keys(m.approved_code_sha256).length===11);
c("immutable4104",eq(m.approved_immutable_input_sha256,Object.fromEntries(Object.entries(p.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json")))&&Object.keys(m.approved_immutable_input_sha256).length===4104);
c("workflow",m.approved_workflow_sha256===p.files["WORKFLOW.yml"]);c("handoff",m.approved_input_handoff_sha256===p.files["ACCEPTED59_HANDOFF.json"]);
c("source_authorities",eq(m.approved_source_authorities,p.source_authorities));c("source",eq(m.source,s.source));c("audit",eq(m.audit,s.audit));
c("endpoint",m.module===s.module&&m.endpoint===s.endpoint);c("type",m.complete_source_type===s.complete_source_type);c("audit_type",m.complete_literal_audit_type===s.complete_literal_audit_type);c("telescope",m.public_telescope===s.public_telescope);
c("17_14_five",m.original_binders===17&&m.original_premises===14&&m.conclusion_implications===5);c("no_extra_premise",eq(m.additional_public_premises,[]));
c("public_proof",m.public_statement_unchanged===true&&m.public_proof_changed===true&&m.entire_public_suffix_unchanged===false);
c("independent326",m.static_verification.check_count===326&&m.static_verification.failed===0);c("author4372",m.static_verification.author_current_checks_reproduced===4372&&m.static_verification.author_whole_report_byte_exact===true);
c("no_historical_rerun",m.static_verification.historical_source_suites_reexecuted===false&&m.static_verification.historical_control_suites_reexecuted===false);
c("disabled",p.enabled===false&&m.activation_performed===false);c("no_native_admission",m.native_acceptance===null&&m.new_object===null&&m.compiled===false);
c("Root_finalization",m.finalization.owner==="Root64"&&m.finalization.genuine_current_live_ownership_required===true&&m.finalization.current_snapshot_fence===1);
c("two_replacements",eq(m.finalization.allowed_packet_replacements,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"]));
c("independent_roles",m.independence.current_gate_author==="Cap"&&m.independence.current_reviewer==="Audit"&&m.independence.current_gate_authorship===false);
c("verifier_author_disclosed",m.independence.disclosed_prior_roles.includes("Author of the Case59 original DATA verifier preparation"));
c("coverage",m.coverage.current_files===rows.length&&rows.length===4106&&m.coverage.complete_current_text_inputs===85&&m.coverage.full_binary_rereads===0);
c("failure_retained",m.baseline.status==="FAILED_COMPILE_TIMEOUT"&&m.baseline.native_admission===null);
c("no_execution",m.execution.controller_execution===0&&m.execution.helper_or_AST_execution===0&&m.execution.Lean_or_native_execution===0&&m.execution.original_provider_requests===0&&m.execution.reference_mutations===0);
return {schema:1,status:r.every(x=>x.pass)?"PASS_CURRENT_CONTEXT_PRUNING59_REVIEW_SCHEMA":"FAIL_CURRENT_CONTEXT_PRUNING59_REVIEW_SCHEMA",check_count:r.length,failed:r.filter(x=>!x.pass).length,records:r};
}
