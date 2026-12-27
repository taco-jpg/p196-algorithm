"use strict";
function reviewCorrectedTwentiethVerifier(I,H) {
 const checks=[],add=(check,passed)=>checks.push({check,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,D=JSON.parse(I.delta),P=JSON.parse(I.producers);
 add("current.exact21751",fp(I.current).bytes===21751&&fp(I.current).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 add("historical.exact21731",fp(I.prior).bytes===21731&&fp(I.prior).sha256==="28e888ceb6af3f4af525b2c77e9b3a8925abb9555c6171c97c48c071a626fb28");
 add("delta.exactly_two",D.operations.length===2);
 let x=I.prior;for(const [i,o]of D.operations.entries()){add("delta.forward_unique:"+i,x.split(o.before).length-1===1);x=x.replace(o.before,o.after);}add("delta.full_forward",x===I.current);
 x=I.current;for(const [i,o]of [...D.operations].reverse().entries()){add("delta.reverse_unique:"+i,x.split(o.after).length-1===1);x=x.replace(o.after,o.before);}add("delta.full_inverse",x===I.prior);
 add("producer.controller",fp(I.controller).sha256===P.current_native_producer.sha256);
 add("producer.workflow",fp(I.workflow).sha256===P.current_export_producer.sha256);
 const n=I.controller.match(/^SCHEMA = '([^']+)'$/m)?.[1],e=I.workflow.match(/manifest=\{'schema':'([^']+)'/)?.[1];
 add("schema.native_join",I.current.match(/run\.schema==="([^"]+)"/)?.[1]===n+"-receipt"&&n+"-receipt"===P.current_native_producer.schema);
 add("schema.export_join",!!e&&I.current.match(/exported\.schema==="([^"]+)"/)?.[1]===e&&e===P.current_export_producer.schema);
 const api=["decodeCompactProjection","compactBase64Decode","compactUTF8"];
 add("codec.exact",fp(I.codec).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 add("codec.complete_used_API",same([...new Set([...I.current.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(m=>m[1]))],api)&&same(P.codec.required_exports,api));
 for(const a of api)add("codec.declared:"+a,new RegExp("function\\s+"+a+"\\s*\\(").test(I.codec));
 add("interface.one_decode_call",I.current.split("C.decodeCompactProjection(").length-1===1);
 add("interface.log_provenance",I.current.includes('A.original_log_binding.acquisition_owner==="root"&&A.original_log_binding.original_acquisitions===1'));
 add("interface.control_commit",I.current.includes('A.control_review_binding.review_commit===input.control_review_commit'));
 add("limits.separate300_1200",P.supplier_limits.cpu_seconds===300&&P.supplier_limits.wall_seconds===300&&P.consumer_limits.cpu_seconds===1200&&P.consumer_limits.wall_seconds===1200);
 add("actual.pending",P.actual_new_head===null&&P.actual_new_run===null&&P.actual_new_object===null&&P.original_verifier_invocations===0&&P.compact_decoder_invocations===0);
 const failed=checks.filter(x=>!x.passed);
 return{schema:1,status:failed.length?"REJECTED_CURRENT_CORRECTED_VERIFIER_STATIC_REVIEW":"PASS_CURRENT_CORRECTED_VERIFIER_STATIC_REVIEW",check_count:checks.length,checks,failed,verifier_executed:false,codec_executed:false,old_suites_repeated:false};
}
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
 const omissions=Object.keys(P.files).filter(p=>p.endsWith(".olean")).map(p=>E.bootstrap+p).sort();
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

"use strict";
function reviewTwentiethControlJoin(I,H){
 const F=I.files,J=k=>JSON.parse(F[k]),R=J("controls/INDEPENDENT_CONTROL_REVIEW.json"),S=J("controls/SOURCE_READBACK.json"),P=J("current_gate/gate_pins.json"),Q=J("current_gate/CONTROL_REVIEW_REQUIREMENTS.json"),E=J("context/CURRENT_ORIGINAL_CONTEXT.json");
 const checks=[],add=(check,passed)=>checks.push({check,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 add("controls.genuine_identity",fp(F["controls/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="effa71065fe8a2e4fb5fde42773fdd5da0bae3ff28423b2e220cb93cbaf5e91a"&&fp(F["controls/INDEPENDENT_CONTROL_REVIEW.json"]).git_blob_sha1==="907852f9c16a3891f2210752156830298240f857");
 add("controls.schema_status",R.schema===1&&R.status===Q.required_status);
 add("controls.current_candidate",R.candidate.commit===E.candidate.commit&&R.candidate.tree===E.candidate.whole_tree&&R.candidate.packet_tree===E.candidate.packet_tree&&R.candidate.root===E.candidate_root);
 add("controls.required_eight_fields",Q.required_review_fields.length===8&&Q.required_review_fields.every(k=>Object.hasOwn(R,k)));
 add("controls.scope_limits",same(R.approved_scope,E.scope)&&same(R.approved_limits,E.limits));
 add("controls.code_map",Object.keys(R.approved_code_sha256).length===11&&same(R.approved_code_sha256,P.code_sha256)&&same(R.approved_code_sha256,Q.approved_code_sha256));
 const immutable=Object.fromEntries(Object.entries(P.files).filter(([p])=>p!==P.control_review.file));
 add("controls.immutable_map",Object.keys(immutable).length===3983&&same(R.approved_immutable_input_sha256,immutable));
 add("controls.workflow_handoff",R.approved_workflow_sha256===fp(F["gate/WORKFLOW.yml"]).sha256&&R.approved_input_handoff_sha256===fp(F["gate/ACCEPTED60_HANDOFF.json"]).sha256);
 add("controls.claim_snapshot",same(R.current_claim,Q.current_claim)&&R.claim_is_issuance_snapshot===true&&R.Root_live_authority_check_required===true);
 add("controls.full_types",R.complete_source_type===E.endpoint.literal_type&&R.complete_literal_audit_type===E.endpoint.audit_literal_type&&R.public_telescope===E.endpoint.public_telescope);
 add("controls.no_native_credit",R.enabled===false&&R.native_acceptance===false&&R.new_object===null&&R.actual_head===null&&R.actual_run===null);
 add("controls.completed_review_counts",R.static_verification.independent_check_count===275&&R.static_verification.independent_failed===0&&R.static_verification.current_author_check_count===72&&R.static_verification.current_author_failed===0&&R.static_verification.historical_212_executed===false);
 add("controls.qualified_separate_context",R.qualifications.some(x=>x.includes("Uniform")&&x.includes("separate activation requirements")));
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_GENUINE_CURRENT_CONTROL_CONTEXT_JOIN":"FAIL_GENUINE_CURRENT_CONTROL_CONTEXT_JOIN",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),control_suite_repeated:false};
}
"use strict";
function reviewTwentiethFinalContext(I,H){
 const F=I.files,J=k=>JSON.parse(F[k]),E=J("final_context/CURRENT_ORIGINAL_CONTEXT.json"),T=J("final_context/ROOT_INPUT_TEMPLATE.json"),B=J("context/CURRENT_ORIGINAL_CONTEXT.json"),BT=J("context/ROOT_INPUT_TEMPLATE.json"),D=J("final_context/CONTEXT_CONTROL_DELTA.json"),ID=J("final_context/CONTROL_REVIEW_IDENTITY.json"),R=J("controls/INDEPENDENT_CONTROL_REVIEW.json");
 const checks=[],add=(check,passed)=>checks.push({check,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const be={"CURRENT_ORIGINAL_CONTEXT.json":B,"ROOT_INPUT_TEMPLATE.json":BT},af={"CURRENT_ORIGINAL_CONTEXT.json":E,"ROOT_INPUT_TEMPLATE.json":T};
 const forward=JSON.parse(JSON.stringify(be)),reverse=JSON.parse(JSON.stringify(af)),get=(o,p)=>p.reduce((x,k)=>x[k],o),put=(o,p,v)=>{let x=o;for(const k of p.slice(0,-1))x=x[k];x[p.at(-1)]=v;};
 add("final.exact_seven_operations",D.operations.length===7);
 for(const [i,op] of D.operations.entries()){add("delta.before:"+i,same(get(be[op.file],op.path),op.before));add("delta.after:"+i,same(get(af[op.file],op.path),op.after));put(forward[op.file],op.path,op.after);}
 for(const op of [...D.operations].reverse())put(reverse[op.file],op.path,op.before);
 add("delta.whole_forward",same(forward,af));
 add("delta.context_whole_inverse",JSON.stringify(reverse["CURRENT_ORIGINAL_CONTEXT.json"],null,2)+"\n"===F["context/CURRENT_ORIGINAL_CONTEXT.json"]);
 add("delta.template_whole_inverse",JSON.stringify(reverse["ROOT_INPUT_TEMPLATE.json"],null,2)+"\n"===F["context/ROOT_INPUT_TEMPLATE.json"]);
 const desc=E.authority.current_control_review,rb=fp(F["controls/INDEPENDENT_CONTROL_REVIEW.json"]);
 add("controls.current_descriptor",desc.commit==="5598e6874cd402d5951027442e1c87b6ad80bae9"&&desc.candidate_commit===E.candidate.commit&&desc.status===R.status&&["bytes","sha256","git_blob_sha1","mode"].every(k=>desc[k]===rb[k]));
 add("controls.identity_exact",same(desc,ID.descriptor)&&same(ID.actual_raw_commit,J("controls/RAW_COMMIT.json")));
 add("controls.template_complete",T.control_review_commit===desc.commit&&T.actual.control_review_binding.review_commit===desc.commit&&["bytes","sha256","git_blob_sha1","mode"].every(k=>T.actual.control_review_binding[k]===rb[k])&&same(T.required_current_resolution.final_control,desc));
 add("controls.saved_exact",T.required_saved_originals.current_control_review.file==="CURRENT_CONTROL_REVIEW.json"&&T.required_saved_originals.current_control_review.review_commit===desc.commit&&["bytes","sha256","git_blob_sha1","mode"].every(k=>T.required_saved_originals.current_control_review[k]===rb[k]));
 add("actual.still_null",Object.values(E.actual).every(x=>x===null)&&E.authority.activation===null&&Object.entries(T.actual).filter(([k])=>k!=="control_review_binding").every(([,v])=>v===null));
 add("execution.still_zero",Object.values(E.provenance.current_Twentieth_invocations).every(x=>x===0)&&D.original_verifier_invocations===0&&D.compact_decoder_invocations===0&&D.native_execution===0);
 const raw=J("final_context/RAW_COMMIT.json"),packet=J("final_context/RAW_PACKET.json");
 add("git.raw_final",raw.sha==="df1a50935cbdd2e5ceb70d45ba95af039203e932"&&raw.tree.sha==="55b3a24aafbd4fc36dcae8d28df79f80f95774bd"&&same(raw.parents.map(x=>x.sha),["7fcc49aae9f3841f626902b8c90d19b7850ef873"]));
 add("git.actual_packet",packet.sha==="3129ff53301e6e0ff1ef74568c11438439181ff2"&&packet.truncated===false&&packet.tree.filter(x=>x.type==="blob").length===29);
 add("git.exact_computed_packet",H.buildGitTree(I.coverage,H).sha===packet.sha);
 for(const r of I.coverage){const p=packet.tree.find(x=>x.path===r.path&&x.type==="blob");add("git.identity:"+r.path,!!p&&p.sha===r.git_blob_sha1&&p.size===r.bytes&&p.mode===r.mode);
   if(r.body_key){const s=r.body_key==="__hash_helper__"?I.hash_helper:F[r.body_key],b=fp(s);add("body.whole:"+r.path,b.git_blob_sha1===r.git_blob_sha1&&b.bytes===r.bytes&&b.mode===r.mode);}
   else add("body.qualified_runtime_reuse:"+r.path,r.path==="reference/runtime_manifest.json"&&r.git_blob_sha1===E.runtime_manifest_identity.git_blob_sha1&&r.bytes===E.runtime_manifest_identity.bytes);
 }
 add("current.no_new_proof_or_premise",same(E.endpoint,B.endpoint)&&same(E.target,B.target)&&same(E.scope,B.scope)&&same(E.reference_bindings,B.reference_bindings));
 add("current.no_verifier_codec_native_change",same(E.current_original_api,B.current_original_api)&&same(E.runtime,B.runtime)&&same(E.limits,B.limits)&&same(E.authority.native_task_snapshot,B.authority.native_task_snapshot));
 add("current.no_self_approval",E.current_original_api.verifier.independent_code_acceptance===null&&E.current_original_api.verifier.current_independent_review_owner==="Uniform");
 const author=J("final_context/CURRENT_CONTROL_BINDING_CHECKS.json");
 add("author.saved_report_only",author.check_count===35&&Array.isArray(author.failed)&&author.failed.length===0);
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_CURRENT_FINAL_ORIGINAL_CODE_CONTEXT_JOIN":"FAIL_CURRENT_FINAL_ORIGINAL_CODE_CONTEXT_JOIN",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),author_checker_executed:false,verifier_executed:false,codec_executed:false,project_or_native_execution:false};
}

function aggregateTwentiethReviews(sections){
 const checks=sections.flatMap(s=>s.report.checks.map(c=>({check:s.name+"."+c.check,passed:c.passed})));
 return {schema:1,status:checks.every(c=>c.passed)?"PASS_TWENTIETH60_CURRENT_ORIGINAL_CODE_CONTEXT_DATA":"FAIL_TWENTIETH60_CURRENT_ORIGINAL_CODE_CONTEXT_DATA",check_count:checks.length,sections:sections.map(s=>({name:s.name,status:s.report.status,check_count:s.report.check_count,failed:s.report.failed.length})),checks,failed:checks.filter(c=>!c.passed),original_verifier_invocations:0,compact_decoder_invocations:0,provider_original_requests:0,project_or_native_execution:0,historical_suites_repeated:false};
}
function reviewTwentiethCurrentOriginalContext(I,H){
 const F=I.files;
 return aggregateTwentiethReviews([
  {name:"corrected_verifier",report:reviewCorrectedTwentiethVerifier({delta:F["corrected_verifier/VERIFIER_SCHEMA_DELTA.json"],producers:F["corrected_verifier/CURRENT_PRODUCER_BINDINGS.json"],current:F["corrected_verifier/VERIFY_TWENTIETH60_ORIGINAL.js"],prior:F["prep/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"],controller:F["gate/run_gate.py"],workflow:F["gate/WORKFLOW.yml"],codec:F["corrected_verifier/COMPACT_PROJECTION_CODEC.js"]},H)},
  {name:"base_context",report:reviewTwentiethCurrentContextBase(I,H)},
  {name:"genuine_controls",report:reviewTwentiethControlJoin(I,H)},
  {name:"final_context",report:reviewTwentiethFinalContext(I,H)}
 ]);
}
