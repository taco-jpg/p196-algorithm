"use strict";
function reviewTwentiethCurrentContextBase(I,H) {
 const F=I.files,J=k=>JSON.parse(F[k]),E=J("context/CURRENT_ORIGINAL_CONTEXT.json"),P=J("current_gate/gate_pins.json"),D=J("prep/CONTEXT_DRAFT.json"),A=J("supplier/ROOT_NATIVE_ACCEPTANCE.json"),S=J("supplier/ACCEPTED_OBJECT_SNAPSHOT60.json"),O=J("supplier/ACCEPTED_PREVIOUS59_IMPORTS.json"),M=J("gate/accepted_imports.json"),G=J("gate/EXACT_SOURCE_CLOSURE.json"),Q=J("current_gate/CONTROL_REVIEW_REQUIREMENTS.json"),API=J("current_gate/ORIGINAL_INPUT_API_CONTRACT.json"),T=J("context/ROOT_INPUT_TEMPLATE.json");
 const checks=[],add=(check,passed)=>checks.push({check,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,scope={accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 add("gate.exact_current_candidate",E.candidate.commit==="6b90d72edaaaa409958a5c61193d1f29161983f3"&&E.candidate.packet_tree==="b38cbb3c6e9195f26d314c03706e0318cffa3331"&&E.candidate.whole_tree==="406ff726b6e6fe877a002efeccfcb6a87365d32e"&&E.candidate.root===E.candidate_root);
 add("gate.disabled",P.enabled===false);
 add("scope.current60_1_1_3",same(E.scope,scope)&&same(P.new_scope,scope)&&same(Q.approved_scope,scope));
 add("limits.consumer1200",same(E.limits,limits)&&same(P.limits,limits)&&same(Q.limits,limits)&&same(API.consumer_limits,limits));
 add("limits.supplier300",A.limits.cpu_seconds===300&&A.limits.wall_seconds===300&&same(API.supplier_limits,A.limits)&&same(E.authority.supplier_native_admission.supplier_limits,A.limits));
 add("target.exact",same(E.target,P.targets[0])&&P.targets.length===1&&same(J("gate/TARGETS.json").targets,P.targets));
 add("route.exact",E.branch===P.proposed_branch&&E.workflow===P.proposed_workflow&&E.candidate_root==="research/checkpoints/f86-fourteen-three-nine-seven-twentieth-native-20261225");
 add("claim.frozen_exact",same(E.authority.native_task_snapshot,J("gate/ACTUAL_NATIVE_CLAIM.json"))&&same(E.authority.native_task_snapshot.task,Q.current_claim)&&P.native_task_fence===5&&Q.current_claim.fence===5&&E.authority.native_task_snapshot.activation_authority===false);

 add("manifest.actual60",M.imports.length===60&&E.accepted_import_count===60&&fp(F["gate/accepted_imports.json"]).sha256===E.accepted_imports_sha256&&P.closure.sha256===E.accepted_imports_sha256);
 add("manifest.previous59_exact",same(M.imports.slice(0,59),O.imports)&&O.imports.length===59);
 add("manifest.previous_providers_exact",Object.entries(O.providers).every(([k,v])=>same(M.providers[k],v)));
 const snapshot=Object.fromEntries(M.imports.map(r=>[r.module.replaceAll(".","/")+".olean",r.object.sha256]));
 add("snapshot.actual60",Object.keys(snapshot).length===60&&same(snapshot,E.expected_snapshot)&&same(snapshot,S.objects)&&same(snapshot,A.accepted_after.object_snapshot));
 const last=M.imports[59],loc=J("supplier/SOURCE_OBJECT_LOCATORS.json");
 add("supplier.actual_a739",A.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"&&A.native_acceptance===true&&E.authority.supplier_native_admission.commit==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&last.original_acceptance.commit===E.authority.supplier_native_admission.commit);
 add("supplier.whole_receipt_identity",fp(F["supplier/ROOT_NATIVE_ACCEPTANCE.json"]).sha256===E.authority.supplier_native_admission.sha256&&fp(F["supplier/ROOT_NATIVE_ACCEPTANCE.json"]).git_blob_sha1===E.authority.supplier_native_admission.git_blob_sha1&&same(last.original_acceptance.full_original_root_receipt,A));
 add("supplier.exact_source_object",same(last.source,loc.source)&&same(last.object,loc.object));
 add("supplier.raw_permission_modes",last.object.original_zip_mode_raw===33188&&last.object.original_permission_mode===420&&last.object.original_zip_mode===420);
 add("supplier.no_consumer_credit",J("gate/ACCEPTED60_HANDOFF.json").new_consumers_accepted===false&&G.new_consumer_native_acceptance===null);
 const nodes=Object.keys(G.graph),edges=Object.values(G.graph).flat();
 add("graph.exact",same(E.expected_graph,G.graph)&&same(E.expected_graph,D.expected_graph));
 add("graph.61_98_5",nodes.length===61&&edges.filter(x=>nodes.includes(x)).length===98&&edges.filter(x=>!nodes.includes(x)).length===5&&edges.filter(x=>!nodes.includes(x)).every(x=>x==="Std")&&G.all_nodes_reachable_from_target===true);
 add("graph.context_exact",E.closure.nodes===61&&E.closure.project_edges===98&&E.closure.standard_edges===5&&E.closure.reachable===61&&E.closure.exact_pinned_graph===true);

 const R=J("prep/reference/twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"),RA=J("prep/reference/twentieth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),src=F["prep/reference/"+E.target.source_file],aud=F["prep/reference/"+E.target.audit_file],short=E.endpoint.endpoint.split(".").at(-1),st=src.split("theorem "+short)[1]?.split(" := by")[0],at=aud.split("\nexample")[1]?.split(" :=")[0];
 add("source.authority",R.status==="PASS_UNCOMPILED"&&E.authority.current_source_review.review_commit==="f5d5e3635d49b5fc9d4288e2cc999fe4aa2f390d"&&E.authority.root_source_authentication==="571dfbe54c94f4c8f21bcb62d2bf7a9c27978b02"&&RA.source.commit==="f1300886f27fab2d29a6f47121249655cf0d967f"&&RA.genuine_source_review.commit===E.authority.current_source_review.review_commit);
 add("source.whole_bytes",fp(src).bytes===67892&&fp(src).sha256===E.target.source_sha256&&fp(src).sha256===R.source.sha256);
 add("audit.whole_bytes",fp(aud).bytes===14176&&fp(aud).sha256===E.target.audit_sha256&&fp(aud).sha256===R.audit.sha256);
 add("types.complete_source",typeof st==="string"&&st===E.endpoint.literal_type&&st===R.complete_source_type&&st===RA.complete_source_type&&fp(st).sha256===E.endpoint.literal_type_sha256);
 add("types.complete_literal_audit",typeof at==="string"&&at===E.endpoint.audit_literal_type&&at===R.complete_literal_audit_type&&at===RA.complete_literal_audit_type&&fp(at).sha256===E.endpoint.audit_literal_type_sha256);
 add("types.full_boundary",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&R.original_binders===17&&R.original_premises===14&&R.original_conclusion_implications===5&&E.endpoint.additional_public_premises===0&&R.additional_public_premises===0&&same(E.endpoint.new_public_premises,[])&&same(R.new_public_premises,[]));
 add("types.public_telescope",E.endpoint.public_telescope===R.public_telescope&&E.endpoint.public_telescope===RA.public_telescope&&st.startsWith(E.endpoint.public_telescope)&&at.startsWith(E.endpoint.public_telescope));
 add("types.endpoint_exact",same(J("gate/ENDPOINTS.json").endpoints,[E.endpoint]));
 add("target.uncompiled",E.endpoint.native_acceptance===null&&R.compiled===false&&RA.source_only_uncompiled===true);
 add("runtime.unchanged",same(E.runtime,D.runtime)&&same(E.runtime,P.runtime)&&same(E.runtime_manifest_identity,D.runtime_manifest_identity)&&E.runtime_records_sha256===D.runtime_records_sha256);
 add("runtime.flags_and_paths",same(E.flags,D.flags)&&E.compiler===D.compiler&&E.checker===D.checker&&E.runtime_root===D.runtime_root&&same(E.allowed_axioms,D.allowed_axioms));
 const exports=["decodeCompactProjection","compactBase64Decode","compactUTF8"];
 add("api.current_verifier",same(E.current_original_api.verifier,API.verifier)&&fp(F["corrected_verifier/VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256===API.verifier.sha256&&API.verifier.bytes===21751);
 add("api.complete_codec",same(E.current_original_api.codec,API.codec)&&same(API.codec.required_exports,exports)&&fp(F["corrected_verifier/COMPACT_PROJECTION_CODEC.js"]).sha256===API.codec.sha256&&API.codec.qualified_review==="35b8b267690f05310257dc3137651d62c3e276fb");
 add("api.hash_helpers",same(E.current_original_api.hash_helpers,API.hash_helpers)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(I.hash_helper)[k]===API.hash_helpers[k])&&T.hash_helpers==="HASH_HELPERS.js");
 add("api.log_provenance",same(E.current_original_api.original_log_binding_required_fields,{acquisition_owner:"root",original_acquisitions:1})&&same(T.required_actual_provenance.original_log_binding_required_fields,API.original_log_binding_required_fields));
 add("api.control_commit",same(E.current_original_api.control_review_binding_required_fields,["bytes","sha256","git_blob_sha1","review_commit"])&&same(T.required_actual_provenance.control_review_binding_required_fields,API.control_review_binding_required_fields));
 add("api.template_names",T.verifier==="VERIFY_TWENTIETH60_ORIGINAL.js"&&T.decoder==="COMPACT_PROJECTION_CODEC.js"&&T.root_only_activation_and_original_intake===true);
 add("history.Case_exact",same(E.provenance.prior_Case_invocation_history,A.original_processing_history)&&same(API.prior_Case_invocation_history,A.original_processing_history));
 add("history.Case_truthful_counts",A.original_processing_history.verifier_attempts===2&&A.original_processing_history.completed_verifier_invocations===1&&A.original_processing_history.total_compact_decoder_invocations===1&&A.original_processing_history.total_original_log_requests===1&&A.original_processing_history.total_artifact_requests===0);
 add("actual.current_zero_counts",same(E.provenance.current_Twentieth_invocations,API.current_Twentieth_invocations)&&Object.values(E.provenance.current_Twentieth_invocations).every(x=>x===0));
 add("actual.context_null",Object.keys(E.actual).length===8&&Object.values(E.actual).every(x=>x===null)&&E.provenance.actual_original_fields_remain_null===true);
 add("actual.template_null",Object.keys(T.actual).length===8&&Object.values(T.actual).every(x=>x===null)&&Object.values(T.required_saved_originals).every(x=>x===null));
 add("authority.base_pending",E.authority.current_control_review===null&&E.authority.activation===null&&T.control_review_commit===null&&T.required_current_resolution.final_control===null&&API.current_genuine_control_review===null);
 const C=J("gate/CURRENT_PROJECTION_CONTRACT.json"),X=E.compact_decoder.expected_projection;
 add("projection.nine_paths",C.expected_paths.length===9&&new Set(C.expected_paths).size===9&&same([...C.expected_paths].sort(),X.paths)&&C.projection_schema===X.projection_schema);
 add("projection.source_audit",same(C.source,X.bindings[E.paths.source])&&same(C.audit,X.bindings[E.paths.audit])&&C.source.bytes===67892&&C.source.sha256===E.target.source_sha256&&C.audit.bytes===14176&&C.audit.sha256===E.target.audit_sha256);
 add("projection.bounds",C.raw_bytes_limit===X.raw_bound&&C.compressed_bytes_limit===X.compressed_bound&&C.chunk_bytes===X.chunk_bound&&C.entire_sealed_zip_precedes_projection===true);
 add("projection.pending",C.native_head===null&&C.native_run===null&&C.native_job===null&&C.object===null&&C.source_native_acceptance_claimed===false);
 const workflow=F["gate/WORKFLOW.yml"];
 add("workflow.current_source_pair",workflow.includes("67892")&&workflow.includes(E.target.source_sha256));
 add("workflow.current_audit_pair",workflow.includes("14176")&&workflow.includes(E.target.audit_sha256));
 const omissions=Object.keys(P.files).filter(p=>p.endsWith(".olean")).map(p=>E.bootstrap+"/"+p).sort();
 add("projection.exact_historical_omissions",omissions.length===11&&same(omissions,[...E.export_omission_expectation.historical_objects].sort()));
 add("projection.omission_qualification",E.export_omission_expectation.permitted_other_omission_reason==="python_cache"&&E.export_omission_expectation.full_original_archive_digest_not_recomputed_from_projection===true);
 add("template.current_resolution",same(T.required_current_resolution.candidate,E.candidate)&&same(T.required_current_resolution.expected60_snapshot.objects,snapshot)&&same(T.required_current_resolution.final_export_omissions,E.export_omission_expectation));
 const rows=I.rows.filter(r=>r.type==="blob"),byPath=Object.fromEntries(rows.map(r=>[r.path,r]));
 add("git.current3985",rows.length===3985&&new Set(rows.map(r=>r.path)).size===3985);
 add("references.exact12",Object.keys(E.reference_bindings).length===12&&same(T.known_reference_bindings,E.reference_bindings));
 for(const [path,b] of Object.entries(E.reference_bindings)){
   const row=byPath[path],key=I.path_to_body[path];
   add("reference.git:"+path,!!row&&row.sha===b.git_blob_sha1&&row.size===b.bytes&&row.mode===b.mode);
   add("reference.pin:"+path,path==="gate_pins.json"||P.files[path]===b.sha256);
   if(key)add("reference.whole:"+path,same(fp(F[key]),b));
   else add("reference.qualified_runtime_reuse:"+path,path==="runtime_manifest.json"&&same(b,D.runtime_manifest_identity)&&same(b,E.runtime_manifest_identity));
 }
 const delta=J("context/CONTEXT_DELTA.json"),restored=JSON.parse(JSON.stringify(E)),forward=JSON.parse(JSON.stringify(D));
 add("context.delta12",delta.operations.length===12&&new Set(delta.operations.map(x=>x.key)).size===12);
 for(const op of delta.operations){
   add("context.delta_before:"+op.key,op.before_present?Object.hasOwn(D,op.key)&&same(D[op.key],op.before):!Object.hasOwn(D,op.key));
   add("context.delta_after:"+op.key,same(E[op.key],op.after));
   forward[op.key]=op.after;
 }
 for(const op of [...delta.operations].reverse()){if(op.before_present)restored[op.key]=op.before;else delete restored[op.key];}
 add("context.forward_exact",same(forward,E));
 add("context.whole_inverse_exact",JSON.stringify(restored,null,2)+"\n"===F["prep/CONTEXT_DRAFT.json"]);
 add("context.proof_runtime_not_rewritten",["scope","limits","target","endpoint","expected_graph","toolchain","runtime","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","paths","compact_decoder","actual"].every(k=>same(E[k],D[k])));
 add("context.no_execution",delta.verifier_execution===false&&delta.decoder_execution===false);
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_CURRENT_BASE_CONTEXT_BINDINGS_PENDING_CONTROL_JOIN":"FAIL_CURRENT_BASE_CONTEXT_BINDINGS",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),old_suites_repeated:false,verifier_executed:false,codec_executed:false,project_or_native_execution:false};
}
