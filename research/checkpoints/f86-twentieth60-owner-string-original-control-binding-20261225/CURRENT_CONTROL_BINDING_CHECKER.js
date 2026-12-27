function verifyOwnerRetryFinalContext(F,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||fp(s)[k]===p[k]);
 const c=J("CURRENT_ORIGINAL_CONTEXT.json"),old=J("prior/CURRENT_ORIGINAL_CONTEXT.json"),t=J("ROOT_INPUT_TEMPLATE.json"),ot=J("prior/ROOT_INPUT_TEMPLATE.json"),g=J("CURRENT_CONTROL_REVIEW.json"),id=J("CONTROL_REVIEW_IDENTITY.json"),p=J("reference/gate_pins.json"),d=J("CONTEXT_CONTROL_DELTA.json");
 ck("actual genuine control whole884558",pin(F["CURRENT_CONTROL_REVIEW.json"],id)&&id.bytes===884558&&id.sha256==="889fcb43a9b7ab68a5be9c6acece6588c490e2ce95d5d66fc1fa0a4e30bd3a89");
 ck("current review commit003078",id.commit==="003078c7da50dbd231f52eec378a1b803819395b"&&id.candidate_commit===c.candidate.commit);
 ck("exact current candidate",g.candidate.commit===c.candidate.commit&&g.candidate.packet_tree===c.candidate.packet_tree&&g.candidate.root===c.candidate.root&&g.candidate.tree===c.candidate.whole_tree);
 ck("genuine current inactive status",g.schema===1&&g.status==="PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH60_SOURCE_CONTROL_REVIEW_INACTIVE");
 ck("same current scope limits",eq(g.approved_scope,c.scope)&&eq(g.approved_limits,c.limits));
 ck("all4030 approved immutable hashes",Object.keys(g.approved_immutable_input_sha256).length===4030&&eq(g.approved_immutable_input_sha256,Object.fromEntries(Object.entries(p.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("all11 approved code hashes",Object.keys(g.approved_code_sha256).length===11&&eq(g.approved_code_sha256,p.code_sha256));
 ck("approved current workflow",g.approved_workflow_sha256===fp(F["reference/WORKFLOW.yml"]).sha256);
 ck("approved current handoff",g.approved_input_handoff_sha256===p.files[J("reference/CONTROL_REVIEW_REQUIREMENTS.json").approved_handoff_file]);
 ck("same source and audit pins",g.source.sha256===c.endpoint.source_sha256&&g.audit.sha256===c.endpoint.audit_sha256);
 ck("whole literal source and audit types",g.full_type===c.endpoint.literal_type&&g.complete_source_type===c.endpoint.literal_type&&g.full_literal_type===c.endpoint.audit_literal_type&&g.complete_literal_audit_type===c.endpoint.audit_literal_type);
 ck("full17 14 five",g.original_binders===17&&g.original_premises===14&&g.original_conclusion_implications===5);
 ck("current fresh claim exact",eq(g.current_claim,J("ACTUAL_NATIVE_CLAIM.json").task)&&g.current_claim.fence===1);
 ck("same60 restored snapshot",eq(c.expected_snapshot,old.expected_snapshot)&&Object.keys(c.expected_snapshot).length===60&&c.accepted_import_count===60);
 ck("all12 current reference records unchanged",eq(c.reference_bindings,old.reference_bindings)&&Object.keys(c.reference_bindings).length===12);
 for(const[n,b]of Object.entries(c.reference_bindings))ck("whole current reference "+n,pin(F["reference/"+n],b));
 ck("genuine control is sole current identity",eq(c.authority.current_control_review,id)&&eq(t.required_current_resolution.final_control,id)&&t.control_review_commit===id.commit);
 ck("template current whole review binding",t.actual.control_review_binding.review_commit===id.commit&&pin(F["CURRENT_CONTROL_REVIEW.json"],t.actual.control_review_binding)&&t.required_saved_originals.current_control_review.review_commit===id.commit&&pin(F["CURRENT_CONTROL_REVIEW.json"],t.required_saved_originals.current_control_review));
 ck("only activation remains unresolved",eq(c.preparation_history.pending_context_fields,["authority.activation"])&&c.authority.activation===null);
 ck("current actual fields allnull",Object.values(c.actual).every(x=>x===null)&&Object.entries(t.actual).filter(([n])=>n!=="control_review_binding").every(([,v])=>v===null));
 for(const spec of d.operations){
  let a=J(spec.before_file),b=J(spec.file);const aa=JSON.parse(JSON.stringify(a)),bb=JSON.parse(JSON.stringify(b));
  for(const q of spec.groups){ck(spec.file+" exact before "+q.path[0],eq(aa[q.path[0]],q.before));aa[q.path[0]]=q.after;}
  for(const q of [...spec.groups].reverse()){ck(spec.file+" exact after "+q.path[0],eq(bb[q.path[0]],q.after));bb[q.path[0]]=q.before;}
  ck(spec.file+" full forward",JSON.stringify(aa,null,2)+"\n"===F[spec.file]);ck(spec.file+" full inverse",JSON.stringify(bb,null,2)+"\n"===F[spec.before_file]);ck(spec.file+" before/after whole pins",pin(F[spec.before_file],spec.before)&&pin(F[spec.file],spec.after));
 }
 const closure=J("prior_failure_closure/ROOT_FAILURE_CLOSURE.json"),auth=J("prior_failure_closure/ROOT_FAILURE_AUTHENTICATION.json"),prior=c.provenance.prior_Twentieth_first_attempt;
 ck("Root closure whole pin",pin(F["prior_failure_closure/ROOT_FAILURE_CLOSURE.json"],prior.Root_failure_closure)&&prior.Root_failure_closure.commit==="201e5689544a7bbafa50737900c5c23e16b4887e");
 ck("Root closure exact status",closure.status==="ROOT_ACCEPTED_ACTUAL_BOOTSTRAP_FAILURE_NO_NATIVE_ADMISSION"&&auth.status==="PASS_ROOT_GENUINE_FIRST_FAILURE_AND_READBACK");
 ck("Root authentication whole pin",pin(F["prior_failure_closure/ROOT_FAILURE_AUTHENTICATION.json"],prior.Root_failure_authentication));
 ck("genuine old failure review resolved",prior.independent_failure_review_pending_locator===false&&eq(prior.genuine_failure_review,auth.genuine_review)&&eq(prior.genuine_failure_readback,auth.genuine_readback));
 ck("first attempt1 0 1 0 closed",closure.originals.LOG===1&&closure.originals.ART===0&&closure.originals.compact_decoder===1&&closure.originals.success_verifier===0&&closure.originals.log_closed===true&&prior.LOG===1&&prior.ART===0&&prior.decoder_invocations===1&&prior.success_verifier_invocations===0);
 ck("fresh counters remain0",Object.values(c.provenance.current_Twentieth_invocations).every(x=>x===0)&&eq(c.provenance.current_Twentieth_invocations,old.provenance.current_Twentieth_invocations));
 ck("no gate change",d.gate_changed===false&&p.enabled===false&&p.native_task_fence===1);
 ck("unchanged verifier21751",fp(F["VERIFY_TWENTIETH60_ORIGINAL.js"]).bytes===21751&&fp(F["VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 ck("unchanged codec14038",fp(F["COMPACT_PROJECTION_CODEC.js"]).bytes===14038&&fp(F["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 ck("all3 codec exports preserved",eq(c.current_original_api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("supplier300 consumer1200 preserved",c.authority.supplier_native_admission.supplier_limits.cpu_seconds===300&&c.authority.supplier_native_admission.supplier_limits.wall_seconds===300&&c.limits.cpu_seconds===1200&&c.limits.wall_seconds===1200);
 ck("originals and native authority retained byRoot",t.root_only_activation_and_original_intake===true);
 const failed=C.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_CURRENT_CONTROL_CONTEXT_BINDING":"PASS_CURRENT_OWNER_RETRY_CONTROL_CONTEXT_DATA",check_count:C.length,failed_count:failed.length,failed,checks:C,verifier_invocations:0,decoder_invocations:0,native_processes:0,original_provider_requests:0,historical_suites_rerun:false};
}
