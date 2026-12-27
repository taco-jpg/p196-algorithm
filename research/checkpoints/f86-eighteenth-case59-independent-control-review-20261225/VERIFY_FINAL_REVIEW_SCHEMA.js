"use strict";
function verifyCase59ReviewSchema(main,files,git,H) {
 const pin=JSON.parse(files["gate_pins.json"]),req=JSON.parse(files["CONTROL_REVIEW_REQUIREMENTS.json"]),r=[];
 const ck=(id,pass)=>r.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 ck("schema-one",main.schema===1);
 ck("required-current-status",main.status===req.required_status);
 ck("exact-candidate",main.candidate.commit===git.commit.sha&&main.candidate.tree===git.commit.tree.sha&&main.candidate.packet_tree===git.packet.sha);
 ck("scope",eq(main.approved_scope,pin.new_scope));
 ck("limits",eq(main.approved_limits,pin.limits));
 ck("ten-code-fields",Object.keys(main.approved_code_sha256).length===10&&eq(main.approved_code_sha256,Object.fromEntries(req.code_files.map(p=>[p,pin.files[p]]))));
 ck("all3642-immutable-approvals",Object.keys(main.approved_immutable_input_sha256).length===3642&&eq(main.approved_immutable_input_sha256,Object.fromEntries(Object.entries(pin.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("workflow",main.approved_workflow_sha256===pin.files["WORKFLOW.yml"]);
 ck("handoff",main.approved_input_handoff_sha256===pin.files["ACCEPTED59_HANDOFF.json"]);
 ck("actual-source-schema",eq(main.approved_source_authorities,pin.source_authorities));
 ck("source-hash",main.source.sha256===pin.targets[0].source_sha256&&main.source.bytes===96184);
 ck("audit-hash",main.audit.sha256===pin.targets[0].audit_sha256&&main.audit.bytes===13914);
 const ep=JSON.parse(files["ENDPOINTS.json"]).endpoints[0];
 ck("full-source-type",main.complete_source_type===ep.literal_type);
 ck("full-literal-audit",main.complete_literal_audit_type===ep.audit_literal_type);
 ck("full-telescope",main.public_telescope===ep.public_telescope&&main.public_telescope.startsWith("\n"));
 ck("17-14-five",main.original_binders===17&&main.original_premises===14&&main.conclusion_implications===5&&eq(main.additional_public_premises,[]));
 ck("inactive-native-boundary",main.native_acceptance===null&&main.new_object===null&&main.compiled===false&&main.activation_performed===false&&main.control_approval===true);
 ck("role-separation",main.independence.current_gate_author==="/root/cap_continuation"&&main.independence.current_control_reviewer==="/root/audit_existing"&&main.independence.current_controller_authorship_by_reviewer===false);
 ck("claim-snapshot",main.claim_is_issuance_snapshot_only===true&&main.finalization.genuine_current_live_ownership_required===true&&main.finalization.owner==="Root64");
 ck("bounded-finalization",eq(main.finalization.allowed_packet_replacements,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])&&main.finalization.all_other_pin_fields_and_all_3642_immutable_inputs_unchanged===true);
 ck("actual11965-checks",main.static_verification.check_count===11965&&main.static_verification.failed===0);
 ck("actual3878-author",main.static_verification.author_check_count===3878&&main.static_verification.author_complete_ordered_report_byte_exact===true);
 ck("no-original-repetition",main.static_verification.old_original_12254_reexecuted===false&&main.execution.original_endpoint_requests===0&&main.execution.native===0&&main.execution.lean===0);
 ck("coverage-qualified",main.coverage.whole_text_bodies===75&&main.coverage.fresh_complete_current_saved_Git===42&&main.coverage.exact_previous_complete_body_reuses===33&&main.coverage.no_fresh_all_binary_read_claim===true);
 ck("historical-vs-current-cones",main.source_scope.historical_source_freeze.accepted_inputs===57&&main.source_scope.historical_source_freeze.pending_inputs===2&&main.source_scope.current_dependency_resolution.accepted_inputs===59&&main.source_scope.current_dependency_resolution.pending_inputs===0);
 for(const [i,a]of git.ancestors.entries()){ck("current-ancestor-hash:"+i,H.hashEntries(a.current.tree,H)===a.current.sha);ck("parent-ancestor-hash:"+i,H.hashEntries(a.parent.tree,H)===a.parent.sha);}
 return {schema:1,status:r.every(x=>x.pass)?"PASS_EXACT_CASE59_REVIEW_SCHEMA":"FAIL_EXACT_CASE59_REVIEW_SCHEMA",check_count:r.length,failed:r.filter(x=>!x.pass),records:r};
}
