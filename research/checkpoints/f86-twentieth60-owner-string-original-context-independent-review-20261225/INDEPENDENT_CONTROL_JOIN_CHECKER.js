function reviewTwentiethOwnerRetryControlJoin(files,H) {
 const same=(a,b)=>H.canon(a)===H.canon(b),checks=[],check=(name,pass)=>checks.push({name,pass:pass===true}),J=p=>JSON.parse(files[p]);
 const C=J("controls/INDEPENDENT_CONTROL_REVIEW.json"),P=J("gate/gate_pins.json"),R=J("gate/CONTROL_REVIEW_REQUIREMENTS.json"),E=J("context/CURRENT_ORIGINAL_CONTEXT.json"),raw=J("evidence/CURRENT_CONTROL_COMMIT.json");
 const pin=H.fingerprint(files["controls/INDEPENDENT_CONTROL_REVIEW.json"]),immutable=Object.fromEntries(Object.entries(P.files).filter(([k])=>!R.immutable_approval_excludes_only.includes(k)));
 check("controls.actual_main_identity",pin.bytes===884558&&pin.sha256==="889fcb43a9b7ab68a5be9c6acece6588c490e2ce95d5d66fc1fa0a4e30bd3a89"&&pin.git_blob_sha1==="5f393207a558bfb10036e0142afd4fb256d836a7");
 check("controls.genuine_parent",raw.sha==="003078c7da50dbd231f52eec378a1b803819395b"&&same(raw.parents.map(x=>x.sha),[E.candidate.commit])&&raw.tree.sha==="55a31250da0d704346c92d670777f6535cd7ae5d");
 check("controls.current_candidate",C.candidate.commit===E.candidate.commit&&C.candidate.tree===E.candidate.whole_tree&&C.candidate.packet_tree===E.candidate.packet_tree&&C.candidate.root===E.candidate_root);
 check("controls.required_schema",C.schema===1&&C.status===R.required_status&&R.required_review_fields.every(k=>Object.prototype.hasOwnProperty.call(C,k)));
 check("controls.scope_limits",same(C.approved_scope,E.scope)&&same(C.approved_limits,E.limits));
 check("controls.whole_current_immutable_map",same(C.approved_immutable_input_sha256,immutable)&&Object.keys(immutable).length===4030);
 check("controls.whole_current_code_map",same(C.approved_code_sha256,Object.fromEntries(R.code_files.map(k=>[k,P.files[k]])))&&Object.keys(C.approved_code_sha256).length===11);
 check("controls.workflow_handoff",C.approved_workflow_sha256===P.files["WORKFLOW.yml"]&&C.approved_input_handoff_sha256===P.files["ACCEPTED60_HANDOFF.json"]);
 check("controls.same_frozen_claim",same(C.current_claim,E.authority.native_task_snapshot.task)&&C.Root_live_authority_check_required===true&&C.claim_is_issuance_snapshot===true);
 check("controls.exact_full_types",C.complete_source_type===E.endpoint.literal_type&&C.complete_literal_audit_type===E.endpoint.audit_literal_type&&C.public_telescope===E.endpoint.public_telescope);
 check("controls.full_boundary",C.original_binders===17&&C.original_premises===14&&C.original_conclusion_implications===5&&C.additional_public_premises===0&&same(C.new_public_premises,[]));
 check("controls.no_execution_acceptance",C.enabled===false&&C.native_acceptance===false&&C.new_object===null&&C.actual_head===null&&C.actual_run===null&&C.candidate_change_requested===false);
 check("controls.genuine_review_results_not_reexecuted",C.static_verification.independent_check_count===126&&C.static_verification.independent_failed===0&&C.static_verification.current_author_check_count===69&&C.static_verification.current_author_failed===0&&C.static_verification.current_author_report_exact===true&&C.static_verification.historical_suites_rerun===false);
 check("controls.separate_forbidden_executions_zero",["controller","project_helper","Lean","native","original_provider","compact_decoder","original_verifier","historical_suites","branch_ref_main_mutations"].every(k=>C.execution[k]===0));
 const failed=checks.filter(x=>!x.pass);return {schema:1,status:failed.length?"REJECTED_CURRENT_CONTROL_JOIN":"PASS_CURRENT_CONTROL_RECEIPT_JOIN",check_count:checks.length,failed,checks,current_control_commit:raw.sha,current_control_suites_reexecuted:false,original_provider_requests:0,decoder_invocations:0,success_verifier_invocations:0,native_processes:0};
}