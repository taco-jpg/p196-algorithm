"use strict";
function verifyCase59DraftPreparation(files,H) {
 const checks=[],ids=new Set(),eq=(a,b)=>H.canon(a)===H.canon(b);
 function ck(id,passed){if(ids.has(id))throw Error("Duplicate DATA check "+id);ids.add(id);checks.push({check:id,passed:!!passed});}
 const E=JSON.parse(files["CONTEXT.DRAFT.json"]),B=JSON.parse(files["baseline/CONTEXT.json"]),D=JSON.parse(files["VERIFIER_DELTA.json"]);
 const T=JSON.parse(files["prepared_gate/TARGETS.json"]),P=JSON.parse(files["prepared_gate/CURRENT_PROJECTION_CONTRACT.json"]),R=JSON.parse(files["reference/case_review/INDEPENDENT_SOURCE_REVIEW.json"]),A=JSON.parse(files["ROOT_EIGHTEENTH_ADMISSION.json"]);
 const source=files["reference/"+E.target.source_file],audit=files["reference/"+E.target.audit_file],old=files["baseline/VERIFY_EIGHTEENTH58_ORIGINAL.js"],current=files["VERIFY_CASE59_ORIGINAL.DRAFT.js"];
 const print=H.fingerprint;
 ck("baseline.verifier_exact",print(old).bytes===21609&&print(old).sha256==="0ab78098d7f49dab8759d371cc9cbf6aff389cfcea4572050b3c6c72ea96df36");
 ck("delta.baseline_whole",eq(print(old),{bytes:D.baseline.bytes,sha256:D.baseline.sha256,git_blob_sha1:D.baseline.git_blob_sha1,mode:D.baseline.mode}));
 ck("delta.current_whole",eq(print(current),{bytes:D.current.bytes,sha256:D.current.sha256,git_blob_sha1:D.current.git_blob_sha1,mode:D.current.mode}));
 let forward=old;for(let i=0;i<D.operations.length;i++){const o=D.operations[i];ck("delta.forward_domain:"+i,forward.split(o.before).length-1===o.count);forward=forward.split(o.before).join(o.after);}
 ck("delta.exact_full_forward",forward===current);
 let inverse=current;for(let i=D.operations.length-1;i>=0;i--){const o=D.operations[i];ck("delta.inverse_domain:"+i,inverse.split(o.after).length-1===o.count);inverse=inverse.split(o.after).join(o.before);}
 ck("delta.exact_full_inverse",inverse===old);
 ck("delta.only_14_bound_literal_groups",D.operations.length===14&&D.algorithm_changes===false&&D.source_and_schema_binding_changes_only===true);
 ck("decoder.exact_unchanged_algorithm",print(files["COMPACT_PROJECTION_CODEC.js"]).sha256===B.compact_decoder.codec_sha256&&E.compact_decoder.codec_sha256===B.compact_decoder.codec_sha256);
 ck("decoder.genuine_qualified_component",E.compact_decoder.review==="35b8b267690f05310257dc3137651d62c3e276fb"&&E.qualifications.some(x=>x.includes("universal zlib-equivalent")));
 ck("hash.exact_unchanged_helper",print(files["HASH_HELPERS.js"]).sha256==="47ea4d8503dd65e355977859a6d6c9a55151f4778d6da3f4434aa32959195960");
 for(const key of ["limits","toolchain","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","expected_restore_source_mode","expected_restore_object_mode"])ck("baseline.unchanged:"+key,eq(E[key],B[key]));
 ck("scope.exact_59_1_1_3",eq(E.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("source.exact_target_contract",eq(E.target,T.targets[0])&&T.targets.length===1);
 ck("source.identity",print(source).bytes===E.target.source_bytes&&print(source).sha256===E.target.source_sha256&&E.target.source_bytes===96184);
 ck("audit.identity",print(audit).bytes===E.target.audit_bytes&&print(audit).sha256===E.target.audit_sha256&&E.target.audit_bytes===13914);
 const sourceType=source.split("theorem "+E.endpoint.endpoint.split(".").at(-1))[1]?.split(" := by")[0],auditType=audit.split("\nexample")[1]?.split(" :=")[0];
 ck("full_type.source_literal",sourceType===E.endpoint.literal_type&&sourceType===R.complete_source_type&&sourceType===R.full_type);
 ck("full_type.audit_literal",auditType===E.endpoint.audit_literal_type&&auditType===R.complete_literal_audit_type&&auditType===R.full_literal_type);
 ck("full_type.literal_identities",print(sourceType||"").sha256===E.endpoint.literal_type_sha256&&print(auditType||"").sha256===E.endpoint.audit_literal_type_sha256);
 ck("full_type.initial_LF",sourceType?.startsWith("\n")&&auditType?.startsWith("\n")&&E.endpoint.public_telescope.startsWith("\n"));
 ck("full_type.original17_14_five",R.original_binders===17&&R.original_premises===14&&R.original_conclusion_implications===5&&E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&eq(E.endpoint.additional_public_premises,[]));
 ck("full_type.same_original_telescope",sourceType?.startsWith(E.endpoint.public_telescope)&&auditType?.startsWith(E.endpoint.public_telescope)&&R.public_telescope===E.endpoint.public_telescope);
 ck("source.genuine_27d_review",R.status==="PASS_UNCOMPILED"&&R.candidate.commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&E.authority.current_source_review.review_commit==="27d140de8d040acb94331bbaf7a340e48f72e326");
 ck("source.historical_pending_scope_preserved",R.scope.accepted_inputs===57&&R.scope.pending_inputs===2&&R.native_acceptance===null&&R.compiled===false);
 ck("source.Root_authentication",JSON.parse(files["reference/case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]).status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&E.authority.root_source_authentication==="d5ad7f58dec19dd4b90d2bff9424d108067a3ace");
 ck("supplier.actual_d8bff_admission",A.native_acceptance===true&&A.scope.accepted_inputs_before===58&&A.scope.newly_admitted_modules===1&&A.scope.admitted_source_context_after===59&&E.authority.supplier_native_admission.commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad");
 ck("supplier.complete_receipt_identity",print(files["ROOT_EIGHTEENTH_ADMISSION.json"]).sha256===E.authority.supplier_native_admission.sha256);
 const prior=Object.entries(B.expected_snapshot),addition=A.source.module.replaceAll(".","/")+".olean";
 ck("supplier.exact_previous58_snapshot",prior.length===58&&prior.every(([k,v])=>E.expected_snapshot[k]===v));
 ck("supplier.exact_original_new_object",E.expected_snapshot[addition]===A.new_object.sha256&&A.new_object.bytes===8725072&&A.new_object.git_blob_sha1==="a4d8337cf3f6da712fdadad1b9d1af91a48ee42a");
 ck("supplier.exact59_domain",Object.keys(E.expected_snapshot).length===59&&!Object.hasOwn(B.expected_snapshot,addition));
 ck("supplier.mode_fields_distinct",A.new_object.original_zip_mode_raw===33188&&A.new_object.original_permission_mode===420&&A.new_object.original_zip_mode===420);
 ck("graph.exact_old_nodes",Object.entries(B.expected_graph).every(([k,v])=>eq(E.expected_graph[k],v)));
 ck("graph.one_new_target_edge",eq(E.expected_graph[E.target.module],E.target.source_imports)&&eq(E.target.source_imports,[A.source.module]));
 let pe=0,se=0;for(const vs of Object.values(E.expected_graph))for(const d of vs){if(Object.hasOwn(E.expected_graph,d))pe++;else{se++;ck("graph.only_Std:"+se,d==="Std");}}
 const seen=new Set(),todo=[E.target.module];while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);for(const d of E.expected_graph[n]||[])if(Object.hasOwn(E.expected_graph,d))todo.push(d);}
 ck("graph.exact_60_97_5",Object.keys(E.expected_graph).length===60&&pe===97&&se===5&&seen.size===60);
 ck("projection.exact_nine_current_paths",eq(E.compact_decoder.expected_projection.paths,P.expected_paths)&&P.expected_paths.length===9&&new Set(P.expected_paths).size===9);
 ck("projection.exact_current_source",eq(E.compact_decoder.expected_projection.bindings[P.source.path],{bytes:96184,sha256:E.target.source_sha256}));
 ck("projection.exact_current_audit",eq(E.compact_decoder.expected_projection.bindings[P.audit.path],{bytes:13914,sha256:E.target.audit_sha256}));
 ck("projection.same_bounds",E.compact_decoder.expected_projection.raw_bound===16777216&&E.compact_decoder.expected_projection.compressed_bound===4194304&&E.compact_decoder.expected_projection.chunk_bound===24576);
 ck("projection.object_unknown",P.object.bytes===null&&P.object.sha256===null);
 ck("preparation.final_controls_blocked",E.status==="BLOCKED_PENDING_CURRENT_CASE59_GATE_AND_GENUINE_CONTROL_REVIEW"&&E.candidate===null&&E.authority.current_control_review===null);
 ck("preparation.final_manifest_blocked",E.accepted_imports_sha256===null&&E.export_omission_expectation===null&&E.closure.exact_pinned_graph===false);
 ck("preparation.actual_fields_all_null",Object.values(E.actual).every(x=>x===null)&&E.authority.activation===null&&E.authority.native_task_snapshot===null);
 const verify=eval(current+"\nverifyCase59Original");
 const pending=verify({context:E,actual:null},H,{});
 ck("pending.fail_closed_without_originals",pending.status==="BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE"&&pending.native_acceptance===false&&pending.original_endpoint_requests===0);
 ck("pending.all_required_slots_missing",["head","run_id","job_id","attempt","workflow_id","original_log_binding","active_pins_binding","control_review_binding","original_log"].every(k=>pending.missing.includes(k)));
 ck("phase.no_old_complete_suite_reexecution",E.preparation_history.baseline_suite_repeated===false&&E.preparation_history.baseline_review_executed_again===false&&E.preparation_history.baseline_actual_check_count===12254);
 ck("phase.no_current_original_evidence",E.preparation_history.actual_case_evidence_available===false&&E.preparation_history.current_control_review_pending===true);
 const failed=checks.filter(x=>!x.passed);
 return{schema:1,status:failed.length?"REJECTED_CASE59_DRAFT_PREPARATION":"PASS_BOUNDED_CASE59_DRAFT_PREPARATION_BLOCKED",check_count:checks.length,failed,checks,phase:"INACTIVE_DATA_PREPARATION",actual_original_verifier_executed:false,pending_guard_only_executed:true,old12254_suite_reexecuted:false,decoder_suite_reexecuted:false,native_acceptance:false,control_approval:false,original_endpoint_requests:0,project_processes_executed:0};
}
