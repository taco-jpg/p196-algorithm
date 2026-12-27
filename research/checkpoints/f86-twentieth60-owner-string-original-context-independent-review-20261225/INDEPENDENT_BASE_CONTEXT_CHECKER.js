function reviewTwentiethOwnerRetryContextBase(files,H) {
 const checks=[], same=(a,b)=>H.canon(a)===H.canon(b), check=(name,pass)=>checks.push({name,pass:pass===true}), J=p=>JSON.parse(files[p]), pin=t=>H.fingerprint(t);
 const E=J("context/CURRENT_ORIGINAL_CONTEXT.json"),T=J("context/ROOT_INPUT_TEMPLATE.json"),O=J("prior/CURRENT_ORIGINAL_CONTEXT.json"),D=J("context/CONTEXT_DELTA.json"),G=J("context/GRAFT_PROVENANCE.json");
 const P=J("gate/gate_pins.json"),Q=J("gate/CONTROL_REVIEW_REQUIREMENTS.json"),A=J("gate/ORIGINAL_INPUT_API_CONTRACT.json"),C=J("gate/ACTUAL_NATIVE_CLAIM.json");
 const R=J("authority/OWNER_STRING_RETRY_PREPARATION.json"),L=J("authority/OWNER_STRING_ORIGINAL_ACQUISITION_LEDGER.json"),X=J("authority/ROOT_FIRST_NATIVE_TASK_CLOSURE.json").task,F=J("authority/ROOT_FAILURE_CLOSURE.json"),B=J("context/PRIOR_FAILURE_BOUNDARY.json"),S=J("supplier/ROOT_NATIVE_ACCEPTANCE.json");
 const gr=J("evidence/CURRENT_GATE_PACKET.json"),cr=J("evidence/BASE_CONTEXT_PACKET.json"),gc=J("evidence/CURRENT_GATE_COMMIT.json"),cc=J("evidence/BASE_CONTEXT_COMMIT.json");
 const gateRows=Object.fromEntries(gr.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),contextRows=Object.fromEntries(cr.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const expectedGate="6df583ad3548a45796991732f3b35757f27d2851",expectedTask="p196-r64-fourteen-three-nine-seven-twentieth-owner-string-native-60-1-1";
 check("gate.actual_commit_tree_parent",gc.sha===expectedGate&&gc.tree.sha==="25f71eb1d715792c22aa093316d4d0ae45f1e4cf"&&same(gc.parents.map(x=>x.sha),["4697483195c491c6d8e63a3e4bdf38ab408e3ff4"]));
 check("gate.actual_packet_complete",gr.sha==="fb58d3f973fccb95ef6502c3085cdaede5f1f0d0"&&gr.truncated===false&&Object.keys(gateRows).length===4032);
 check("context.actual_commit_tree_parent",cc.sha==="7be8c71c4f35f1b9ec69e90416ae536d4d6165a1"&&cc.tree.sha==="c240f03e2082e09927f313530d751689228ce901"&&same(cc.parents.map(x=>x.sha),["a941bfc5352d6037a31d60aceed511c516b02172"]));
 check("context.actual_packet_complete",cr.sha==="f45b815193b601a98d5aa9aebe849813bcb20ce3"&&cr.truncated===false&&Object.keys(contextRows).length===34);
 check("context.exact_current_gate",E.candidate.commit===expectedGate&&E.candidate.whole_tree===gc.tree.sha&&E.candidate.packet_tree===gr.sha&&E.candidate_root===E.candidate.root&&E.candidate_root==="research/checkpoints/f86-twentieth60-owner-string-native-20261225");
 check("context.no_unlisted_top_level_fields",same(Object.keys(E).sort(),Object.keys(O).sort()));
 const changed=D.operations.find(x=>x.file==="CURRENT_ORIGINAL_CONTEXT.json").groups.map(x=>x.path[0]);
 check("context.exact_changed_top_level_scope",same(changed,["status","candidate","candidate_root","branch","workflow","authority","reference_bindings","qualifications","preparation_history","provenance"]));
 for(const k of Object.keys(O).filter(k=>!changed.includes(k)))check("context.unchanged."+k,same(E[k],O[k]));
 for(const op of D.operations){
  const before=files[op.file==="CURRENT_ORIGINAL_CONTEXT.json"?"prior/CURRENT_ORIGINAL_CONTEXT.json":"prior/ROOT_INPUT_TEMPLATE.json"],after=files["context/"+op.file],v=JSON.parse(before),w=JSON.parse(after);
  check("delta.before_pin."+op.file,same(pin(before),op.before));check("delta.after_pin."+op.file,same(pin(after),op.after));
  for(const [i,g] of op.groups.entries()){
   let a=v,b=w;for(const k of g.path.slice(0,-1)){a=a[k];b=b[k];}const k=g.path[g.path.length-1];
   check("delta.exact_values."+op.file+"."+i,same(a[k],g.before)&&same(b[k],g.after));a[k]=g.after;b[k]=g.before;
  }
  check("delta.whole_forward_inverse."+op.file,JSON.stringify(v,null,2)+"\n"===after&&JSON.stringify(w,null,2)+"\n"===before);
 }
 check("delta.exact_group_counts",D.operations.length===2&&D.operations[0].groups.length===10&&D.operations[1].groups.length===6);
 for(const [p,b] of Object.entries(E.reference_bindings)){
  const r=gateRows[p],s=contextRows["reference/"+p];
  check("references.actual_gate_and_context."+p,!!r&&!!s&&r.sha===b.git_blob_sha1&&r.size===b.bytes&&r.mode===b.mode&&s.sha===r.sha&&s.size===r.size&&s.mode===r.mode);
  check("references.exact_body_or_prior_runtime_identity."+p,p==="runtime_manifest.json"?same(b,O.reference_bindings[p]):typeof files["reference/"+p]==="string"&&same(pin(files["reference/"+p]),b));
  check("references.pin_manifest."+p,p==="gate_pins.json"||P.files[p]===b.sha256);
 }
 check("references.exact_twelve",Object.keys(E.reference_bindings).length===12&&same(T.known_reference_bindings,E.reference_bindings));
 check("references.only_four_changed",same(Object.keys(E.reference_bindings).filter(p=>!same(E.reference_bindings[p],O.reference_bindings[p])).sort(),["gate_pins.json","CONTROL_REVIEW_REQUIREMENTS.json","run_gate.py","WORKFLOW.yml"].sort()));
 check("route.context_pins_authority",E.branch===P.proposed_branch&&E.branch===R.branch&&E.workflow===P.proposed_workflow&&E.workflow===R.workflow&&E.candidate_root===R.packet_root);
 check("task.exact_frozen_issuance",same(C.task,R.claim)&&same(E.authority.native_task_snapshot,C)&&C.task.taskId===expectedTask&&C.task.agentNumber===64&&C.task.owner==="bowen"&&C.task.fence===1&&C.task.status==="active"&&C.task.resultEventId===null&&C.task.updatedAt===1798390544654&&C.task.expiresAt===1798391444654);
 check("task.strict_pins_requirements",P.native_task===expectedTask&&P.native_task_fence===1&&same(Q.current_claim,C.task));
 check("task.issuance_not_live_activation",C.activation_authority===false&&C.snapshot_role==="GENUINE_NEW_TASK_ISSUANCE_ONLY_ROOT_RECHECKS_LIVE_AUTHORITY"&&Q.claim_is_snapshot_root_live_check_required===true&&E.authority.activation===null);
 check("task.controller_literals_join",files["gate/run_gate.py"].includes('TASK = "'+expectedTask+'"')&&files["gate/run_gate.py"].includes("NATIVE_FENCE = 1")&&files["gate/run_gate.py"].includes('BRANCH = "'+E.branch+'"'));
 check("route.workflow_join",files["gate/WORKFLOW.yml"].includes("branches: ["+E.branch+"]")&&files["gate/WORKFLOW.yml"].includes("P196_TEN_CONTINUATIONS_PACKET: "+E.candidate_root)&&files["gate/WORKFLOW.yml"].includes(E.workflow));
 check("gate.inactive",P.enabled===false&&E.status==="DISABLED_OWNER_STRING_RETRY_CONTEXT_PENDING_GENUINE_CONTROLS_ROOT_ACTIVATION_AND_ORIGINALS");
 check("scope.exact_current",same(E.scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3})&&same(E.scope,P.new_scope)&&same(E.scope,Q.approved_scope));
 check("source.target_retained",same(E.target,P.targets[0])&&same(E.target,O.target)&&same(E.endpoint,O.endpoint));
 check("source.full_boundary_no_added_premise",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&E.endpoint.additional_public_premises===0&&same(E.endpoint.new_public_premises,[])&&E.endpoint.native_acceptance===null);
 check("source.graph_and_pool_retained",E.closure.nodes===61&&E.closure.project_edges===98&&E.closure.standard_edges===5&&E.accepted_import_count===60&&same(E.expected_snapshot,O.expected_snapshot)&&same(E.expected_graph,O.expected_graph));
 check("limits.supplier_consumer_separate",E.limits.cpu_seconds===1200&&E.limits.wall_seconds===1200&&same(E.limits,P.limits)&&same(E.limits,Q.limits)&&same(A.consumer_limits,E.limits)&&same(A.supplier_limits,Q.supplier_limits)&&A.supplier_limits.cpu_seconds===300&&A.supplier_limits.wall_seconds===300);
 check("admission.actual_owner_string_join",S.admission_owner==="Root64 / bowen"&&files["gate/run_gate.py"].includes('and acceptance["admission_owner"] == "Root64 / bowen"'));
 check("admission.exact_prior_authority",same(E.authority.supplier_native_admission,O.authority.supplier_native_admission)&&E.authority.supplier_native_admission.commit==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&pin(files["supplier/ROOT_NATIVE_ACCEPTANCE.json"]).sha256===E.authority.supplier_native_admission.sha256);
 check("actual.all_pending",Object.values(E.actual).every(x=>x===null)&&Object.values(T.actual).every(x=>x===null)&&Object.values(T.required_saved_originals).every(x=>x===null)&&A.actual_new_head===null&&A.actual_new_run===null&&A.actual_new_object===null);
 check("controls.explicit_pending_base",E.authority.current_control_review===null&&T.control_review_commit===null&&T.required_current_resolution.final_control===null&&G.current_control_review===null&&A.current_genuine_control_review===null);
 check("ledger.fresh_task_only",L.task===expectedTask&&L.fence===1&&L.status==="RETRY_PREPARATION_ORIGINALS_UNOPENED"&&L.previous_first_native_originals_closed===true);
 check("ledger.new_slots_zero_null",L.original_log.used===0&&L.original_artifact.used===0&&L.decoder_invocations===0&&L.success_verifier_invocations===0&&["head","run_id","job_id","attempt","workflow_id"].every(k=>L[k]===null));
 check("ledger.context_invocations_zero",Object.values(E.provenance.current_Twentieth_invocations).every(x=>x===0)&&same(E.provenance.current_Twentieth_invocations,A.current_Twentieth_invocations));
 check("failure.old_task_closed_not_reused",X.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-native-60-1-1"&&X.taskId!==expectedTask&&X.fence===5&&X.status==="failed"&&X.resultEventId===10910);
 check("failure.Root_closure_exact",F.status==="ROOT_ACCEPTED_ACTUAL_BOOTSTRAP_FAILURE_NO_NATIVE_ADMISSION"&&F.originals.LOG===1&&F.originals.ART===0&&F.originals.compact_decoder===1&&F.originals.success_verifier===0);
 check("failure.prior_boundary_exact",same(B,JSON.parse(files["prior/ROOT_FAILURE_BOUNDARY.json"]))&&same(E.provenance.prior_Twentieth_first_attempt.actual_boundary,B)&&B.native_run_json===null&&B.compiled_new_object===null&&B.native_acceptance===false);
 const prior=E.provenance.prior_Twentieth_first_attempt;
 check("failure.closed_counts_separate",prior.LOG===1&&prior.ART===0&&prior.decoder_invocations===1&&prior.success_verifier_invocations===0&&prior.original_slots_closed===true&&prior.old_route_never_reused===true);
 check("failure.raw_saved_custody",prior.raw_original_custody==="430c6b878b5574b8afa5a27959797c862d62e184"&&prior.failure_custody.sha==="54db90fa12df6b998a5a2b11d770e152bd492db4");
 check("history.Case_two_attempts_preserved",same(E.provenance.prior_Case_invocation_history,O.provenance.prior_Case_invocation_history)&&E.provenance.prior_Case_invocation_history.verifier_attempts===2&&E.provenance.prior_Case_invocation_history.completed_verifier_invocations===1&&E.provenance.prior_Case_invocation_history.total_compact_decoder_invocations===1);
 check("history.old_context_and_code_review",E.provenance.prior_genuine_code_context_review.commit==="4fe4dd238cbec22a5e9e0d561f9394338c5fb8e7"&&E.provenance.prior_genuine_code_context_review.current_code_identity_unchanged===true&&E.provenance.prior_genuine_code_context_review.retry_context_review_not_inferred===true);
 check("history.frozen_producer_explicitly_historical",G.historical_producer_schema_evidence.file==="CURRENT_PRODUCER_BINDINGS.json"&&G.historical_producer_schema_evidence.basis.includes("Exact retained ce64/df1a schema-literal evidence")&&G.historical_producer_schema_evidence.basis.includes("reference/run_gate.py"));
 check("api.exact_unchanged_current",same(E.current_original_api,O.current_original_api)&&same(E.current_original_api.verifier,A.verifier)&&same(E.current_original_api.codec,A.codec));
 check("api.corrected_verifier_exact",pin(files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"]).bytes===21751&&pin(files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e"&&gateRows[A.verifier.file].sha===A.verifier.git_blob_sha1);
 check("api.codec_exact_three_exports",pin(files["shared/COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&same(A.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"])&&gateRows[A.codec.file].sha===A.codec.git_blob_sha1);
 check("api.log_provenance_not_omitted",same(A.original_log_binding_required_fields,{acquisition_owner:"root",original_acquisitions:1})&&same(T.required_actual_provenance.original_log_binding_required_fields,A.original_log_binding_required_fields));
 check("api.control_provenance_not_omitted",same(A.control_review_binding_required_fields,["bytes","sha256","git_blob_sha1","review_commit"])&&same(T.required_actual_provenance.control_review_binding_required_fields,A.control_review_binding_required_fields));
 check("api.receipt_export_schemas_retained",files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"].includes("p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt")&&files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"].includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1")&&files["gate/run_gate.py"].includes("p196-r64-fourteen-three-nine-seven-twentieth-native-v1")&&files["gate/WORKFLOW.yml"].includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"));
 check("api.nine_paths_and_fingerprints_retained",same(E.compact_decoder,O.compact_decoder)&&E.compact_decoder.expected_projection.paths.length===9&&same(E.paths,O.paths)&&E.compact_decoder.expected_projection.paths.every(p=>files["gate/WORKFLOW.yml"].includes(p)));
 check("api.no_old_route_hardcode_in_verifier",!files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"].includes(O.branch)&&!files["shared/VERIFY_TWENTIETH60_ORIGINAL.js"].includes(X.taskId));
 const author=J("context/CONTEXT_DATA_CHECKS.json");
 check("author.current_report_authenticated_not_reexecuted",author.check_count===119&&author.checks.length===119&&author.checks.every(x=>x.pass===true)&&same(author.failed,[])&&author.historical_suites_rerun===false);
 check("qualification.originals_not_acceptance",E.qualifications.some(x=>x.includes("closed with LOG1, ART0, one decoder and zero success-verifier"))&&E.qualifications.some(x=>x.includes("full archive digest"))&&E.qualifications.some(x=>x.includes("global P196")));
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"REJECTED_RETRY_CONTEXT_BASE":"PASS_BOUNDED_RETRY_CONTEXT_PENDING_CURRENT_CONTROL_BINDING",candidate:expectedGate,context:"7be8c71c4f35f1b9ec69e90416ae536d4d6165a1",check_count:checks.length,failed,checks,original_provider_requests:0,decoder_invocations:0,success_verifier_invocations:0,native_processes:0,historical_suites_rerun:false,author_report_reexecuted:false};
}