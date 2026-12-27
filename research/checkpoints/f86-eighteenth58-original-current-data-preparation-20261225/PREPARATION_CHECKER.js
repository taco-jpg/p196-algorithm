"use strict";
/* Pure DATA preparation checks. Does not inspect or approve any actual run. */
function verifyEighteenth58Preparation(files,H,C,verifyOriginal){
 const E=JSON.parse(files["CONTEXT.json"]),R=JSON.parse(files["reference/accepted_imports.json"]),P=JSON.parse(files["reference/gate_pins.json"]),Q=JSON.parse(files["reference/CONTROL_REVIEW_REQUIREMENTS.json"]),A=JSON.parse(files["authority/INDEPENDENT_CONTROL_REVIEW.json"]);
 const S=files["reference/"+E.target.source_file],L=files["reference/"+E.target.audit_file],M=JSON.parse(files["reference/runtime_manifest.json"]),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,checks=[];
 function ck(name,passed){checks.push({name,passed:!!passed});}
 const reference=Object.fromEntries(Object.keys(E.reference_bindings).map(p=>[p,files["reference/"+p]]));
 const guard=verifyOriginal({context:E,actual:null},H,C);
 ck("pending_guard_blocks_actual_review",guard.status==="BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE"&&guard.native_acceptance===false);
 ck("all_actual_fields_remain_null",Object.values(E.actual).every(x=>x===null));
 ck("exact_scope58_1_1_3",same(E.scope,{accepted_inputs:58,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("exact58_unique_imports",R.imports.length===58&&new Set(R.imports.map(x=>x.module)).size===58);
 const graph=Object.fromEntries(R.imports.map(x=>[x.module,x.imports]));graph[E.target.module]=E.target.source_imports;
 const project=Object.values(graph).flat().filter(x=>x.startsWith("P196.")),standard=Object.values(graph).flat().filter(x=>!x.startsWith("P196."));
 const seen=new Set();function visit(x){if(seen.has(x)||!graph[x])return;seen.add(x);graph[x].filter(y=>graph[y]).forEach(visit);}visit(E.target.module);
 ck("exact59_nodes96_project5_Std",Object.keys(graph).length===59&&project.length===96&&standard.length===5&&seen.size===59&&same(graph,E.expected_graph));
 ck("source_byte_binding",fp(S).bytes===E.target.source_bytes&&fp(S).sha256===E.target.source_sha256);
 ck("audit_byte_binding",fp(L).bytes===E.target.audit_bytes&&fp(L).sha256===E.target.audit_sha256);
 ck("full_source_literal_boundary",S.includes(E.endpoint.full_declaration)&&fp(E.endpoint.literal_type).sha256===E.endpoint.literal_type_sha256);
 ck("full_imported_audit_literal_boundary",L.includes("example"+E.endpoint.audit_literal_type+" := by")&&fp(E.endpoint.audit_literal_type).sha256===E.endpoint.audit_literal_type_sha256);
 ck("full17_14_five",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&E.endpoint.additional_public_premises===0);
 ck("runtime_manifest_identity",fp(files["reference/runtime_manifest.json"]).sha256===E.runtime_manifest_identity.sha256&&M.files.length===5145);
 ck("runtime_records_identity",H.sha256bytes(H.utf8(H.canon(Object.fromEntries(M.files.map(x=>[x.path,x])))))===E.runtime_records_sha256);
 ck("runtime12_mode_absences",same(M.files.filter(x=>x.type==="symlink"&&!Object.hasOwn(x,"mode")).map(x=>x.path),E.runtime_symlink_mode_absence_paths)&&E.runtime_symlink_mode_absence_paths.length===12);
 ck("decoder_identity",fp(files["COMPACT_PROJECTION_CODEC.js"]).sha256===E.compact_decoder.codec_sha256);
 ck("native_runtime_limits_unchanged",same(P.limits,E.limits)&&same(P.runtime,E.runtime));
 ck("only_current_three_stage_order",same(E.stage_order,["compile","official_replay","imported_audit"]));
 for(const row of R.imports)ck("accepted_object_bound:"+row.module,E.expected_snapshot[row.module.replaceAll(".","/")+".olean"]===row.object.sha256);
 for(const [path,pin]of Object.entries(E.reference_bindings))ck("reference_whole_identity:"+path,["bytes","sha256","git_blob_sha1"].every(k=>fp(reference[path])[k]===pin[k]));
 ck("genuine_current_control_identity",fp(files["authority/INDEPENDENT_CONTROL_REVIEW.json"]).sha256===E.authority.current_control_review.sha256&&fp(files["authority/INDEPENDENT_CONTROL_REVIEW.json"]).bytes===E.authority.current_control_review.bytes);
 ck("genuine_current_control_scope_limits",A.schema===1&&A.status===Q.required_status&&same(A.approved_scope,E.scope)&&same(A.approved_limits,E.limits));
 ck("genuine_current_control_complete_immutable_map",same(A.approved_immutable_input_sha256,Object.fromEntries(Object.entries(P.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("genuine_current_control_exact_code_map",same(A.approved_code_sha256,Object.fromEntries(Q.code_files.map(p=>[p,P.files[p]]))));
 ck("genuine_current_control_workflow_handoff",A.approved_workflow_sha256===P.files["WORKFLOW.yml"]&&A.approved_input_handoff_sha256===P.files["ACCEPTED58_HANDOFF.json"]);
 const D=JSON.parse(files["VERIFIER_DELTA.json"]),V=files["VERIFY_EIGHTEENTH58_ORIGINAL.js"];let inverse=V,forward=files["baseline/VERIFY_CARRY57_ORIGINAL.js"],inverseExact=true;
 for(const op of D.full_line_inverses){if(inverse.split(op.after).length!==2||forward.split(op.before).length!==2)inverseExact=false;inverse=inverse.replace(op.after,op.before);forward=forward.replace(op.before,op.after);}
 ck("verifier_complete_inverse_exact",inverseExact&&inverse===files["baseline/VERIFY_CARRY57_ORIGINAL.js"]);
 ck("verifier_complete_forward_exact",forward===V);
 ck("verifier_current_and_baseline_identity",same(fp(V),D.current)&&same(fp(files["baseline/VERIFY_CARRY57_ORIGINAL.js"]),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,D.baseline[k]]))));
 ck("candidate_stays_disabled",P.enabled===false);
 ck("actual_authority_not_invented",E.authority.activation===null);
 return{schema:1,status:checks.every(x=>x.passed)?"PASS_DATA_PREPARATION_ONLY":"FAILED_DATA_PREPARATION",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,actual_original_review_executed:false,native_acceptance:false,pending_guard:guard};
}
