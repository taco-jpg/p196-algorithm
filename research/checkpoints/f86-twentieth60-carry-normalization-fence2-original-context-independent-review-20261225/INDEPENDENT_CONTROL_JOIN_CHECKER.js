function checkCarryFence2Controls(files,H) {
 const C=[],c=(id,pass)=>C.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(files[p]);
 const r=J("controls/INDEPENDENT_CONTROL_REVIEW.json"),raw=J("controls/RAW_COMMIT.json"),p=J("gate/gate_pins.json"),req=J("gate/CONTROL_REVIEW_REQUIREMENTS.json"),g=J("gate/GATE_IDENTITY.json"),claim=J("gate/ACTUAL_NATIVE_CLAIM.json"),E=J("prior/CURRENT_ORIGINAL_CONTEXT.json");
 const pin=H.fingerprint(files["controls/INDEPENDENT_CONTROL_REVIEW.json"]);
 c("controls.genuine_whole_identity",pin.bytes===900258&&pin.sha256==="a9b687f578a1bf34b13fee11bb5af8746446042a896585ead8f13f9a51e7d2fa"&&pin.git_blob_sha1==="37db76d11413452570dd775cf6bba5c83e31c12b");
 c("controls.genuine_raw_parent",raw.sha==="19009474886f7a066147da05546ff010c80990d8"&&eq(raw.parents.map(x=>x.sha),[g.commit]));
 c("controls.exact_candidate",eq(r.candidate,g)&&r.candidate_commit===g.commit);
 c("controls.required_schema",r.schema===1&&r.status===req.required_status&&req.required_review_fields.every(k=>Object.hasOwn(r,k)));
 c("controls.scope_limits",eq(r.approved_scope,E.scope)&&eq(r.approved_limits,E.limits)&&eq(p.new_scope,E.scope)&&eq(p.limits,E.limits));
 const immutable=Object.fromEntries(Object.entries(p.files).filter(([k])=>!req.immutable_approval_excludes_only.includes(k)));
 c("controls.complete_current_immutable_map",eq(r.approved_immutable_input_sha256,immutable)&&Object.keys(immutable).length===4126);
 c("controls.complete_current_code_map",eq(r.approved_code_sha256,Object.fromEntries(req.code_files.map(k=>[k,p.files[k]])))&&Object.keys(r.approved_code_sha256).length===11);
 c("controls.workflow_and_handoff",r.approved_workflow_sha256===p.files["WORKFLOW.yml"]&&r.approved_input_handoff_sha256===p.files["ACCEPTED60_HANDOFF.json"]);
 c("controls.exact_frozen_claim",eq(r.current_claim,claim.task)&&r.current_claim.fence===2&&r.claim_is_issuance_snapshot===true&&r.Root_live_authority_check_required===true);
 c("controls.full_unchanged_types",r.complete_source_type===E.endpoint.literal_type&&r.complete_literal_audit_type===E.endpoint.audit_literal_type&&r.public_telescope===E.endpoint.public_telescope);
 c("controls.original_boundary",r.original_binders===17&&r.original_premises===14&&r.original_conclusion_implications===5&&r.additional_public_premises===0&&eq(r.new_public_premises,[]));
 c("controls.inactive_no_acceptance",r.enabled===false&&r.native_acceptance===false&&r.new_object===null&&r.actual_head===null&&r.actual_run===null&&r.candidate_change_requested===false);
 c("controls.actual_review_results_not_reexecuted",r.static_verification.independent_check_count===45&&r.static_verification.independent_failed===0&&r.static_verification.current_author_check_count===55&&r.static_verification.current_author_failed===0&&r.static_verification.current_author_report_exact===true&&r.static_verification.historical_suites_rerun===false);
 c("controls.review_execution_zero",["controller","project_helper","Lean","native","original_provider","compact_decoder","original_verifier","historical_suites","branch_ref_main_mutations"].every(k=>r.execution[k]===0));
 c("controls.original_context_scope_separate",r.original_data_interface.current_context_review_owner==="uniform_gluing"&&r.original_data_interface.current_context_approval_separate_and_pending===true&&r.original_data_interface.verifier_execution===0&&r.original_data_interface.decoder_execution===0);
 return {schema:1,status:C.every(x=>x.pass)?"PASS_CURRENT_CARRY_FENCE2_CONTROL_RECEIPT_JOIN":"FAIL_CURRENT_CARRY_FENCE2_CONTROL_RECEIPT_JOIN",check_count:C.length,failed:C.filter(x=>!x.pass),checks:C,current_control_commit:raw.sha,current_control_suites_reexecuted:false,original_provider_requests:0,decoder_invocations:0,success_verifier_invocations:0,native_processes:0};
}