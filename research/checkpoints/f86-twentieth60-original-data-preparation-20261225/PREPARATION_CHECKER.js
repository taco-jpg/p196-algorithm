"use strict";
function verifyTwentieth60OriginalPreparation(files,H) {
 const checks=[],same=(a,b)=>H.canon(a)===H.canon(b),check=(id,passed,detail)=>checks.push({id,passed:!!passed,...(detail===undefined?{}:{detail})});
 const E=JSON.parse(files["CONTEXT_DRAFT.json"]),old=JSON.parse(files["historical/CASE59_CONTEXT.json"]),delta=JSON.parse(files["VERIFIER_DELTA.json"]),cd=JSON.parse(files["CONTEXT_DELTA.json"]),schema=JSON.parse(files["INPUT_SCHEMA.json"]),template=JSON.parse(files["ROOT_INPUT_TEMPLATE.json"]);
 const original=files["historical/VERIFY_CASE59_ORIGINAL.js"],current=files["VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"];
 check("baseline.exact_frozen_verifier",H.fingerprint(original).sha256==="8e7d4766ae0ee7f52ede65ea8dac7b5e31159d5652df4248bda4e66a2df3e43b");
 check("current.exact_verifier_identity",same(H.fingerprint(current),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,delta.current[k]]))));
 check("delta.exact13_literal_groups",delta.operations.length===13);
 let forward=original;for(const op of delta.operations){const n=forward.split(op.before).length-1;check("delta.forward_unique:"+op.id,n===1);if(n===1)forward=forward.replace(op.before,op.after);}
 check("delta.complete_forward",forward===current);
 let inverse=current;for(const op of [...delta.operations].reverse()){const n=inverse.split(op.after).length-1;check("delta.inverse_unique:"+op.id,n===1);if(n===1)inverse=inverse.replace(op.after,op.before);}
 check("delta.complete_inverse",inverse===original);
 const reversed=JSON.parse(JSON.stringify(E));for(const op of [...cd.operations].reverse()){check("context.current_binding:"+op.key,same(reversed[op.key],op.after));if(op.before_absent)delete reversed[op.key];else reversed[op.key]=op.before;}
 check("context.complete_inverse",same(reversed,old));
 check("scope.proposed60_1_1_3",same(E.scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
 const target=JSON.parse(files["reference/TARGETS.json"]).targets[0],endpoint=JSON.parse(files["reference/ENDPOINTS.json"]).endpoints[0],review=JSON.parse(files["reference/twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"]),root=JSON.parse(files["reference/twentieth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]),source=files["reference/"+target.source_file],audit=files["reference/"+target.audit_file],projection=JSON.parse(files["reference/CURRENT_PROJECTION_CONTRACT.json"]);
 check("source.exact_target",same(target,E.target));
 check("source.whole_identity",H.fingerprint(source).bytes===67892&&H.fingerprint(source).sha256==="834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b");
 check("audit.whole_identity",H.fingerprint(audit).bytes===14176&&H.fingerprint(audit).sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
 check("endpoint.exact_current_binding",same(endpoint,E.endpoint)&&target.endpoints.length===1&&target.endpoints[0]===endpoint.endpoint);
 const short=endpoint.endpoint.split(".").at(-1),marker="theorem "+short,sourceType=source.split(marker)[1]?.split(" := by")[0],auditType=audit.split("\nexample")[1]?.split(" :=")[0];
 check("types.source_literal_exact",sourceType===endpoint.literal_type&&sourceType===review.complete_source_type&&sourceType===review.full_type);
 check("types.audit_literal_exact",auditType===endpoint.audit_literal_type&&auditType===review.complete_literal_audit_type&&auditType===review.full_literal_type);
 check("types.original17_14_five",endpoint.explicit_arguments===17&&endpoint.proof_premises===14&&endpoint.conclusion_implications===5&&review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5);
 check("types.telescope_initialLF_preserved",endpoint.public_telescope.startsWith("\n")&&sourceType.startsWith(endpoint.public_telescope)&&auditType.startsWith(endpoint.public_telescope)&&endpoint.public_telescope===review.public_telescope);
 check("types.actual_numeric_zero_schema",endpoint.additional_public_premises===0&&review.additional_public_premises===0&&same(endpoint.new_public_premises,[])&&same(review.new_public_premises,[]));
 check("types.full_audit_application",audit.includes(endpoint.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 check("authority.genuine_source_identity",H.fingerprint(files["reference/twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="11b6d6e2e1224eb5c169bc34c646faf88a4f5523f6a5c043359aea9a4fc60ac6"&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="f1300886f27fab2d29a6f47121249655cf0d967f");
 check("authority.root_source_identity",root.status==="PASS_ROOT_GENUINE_TWENTIETH_SOURCE_AUTHENTICATION"&&root.genuine_source_review.commit==="f5d5e3635d49b5fc9d4288e2cc999fe4aa2f390d"&&root.source.commit===review.candidate.commit);
 check("authority.native_not_inferred",review.native_acceptance===null&&review.compiled===false&&root.native_acceptance===false&&root.source_only_uncompiled===true&&root.control_approval===false);
 check("authority.historical_source_scope_retained",same(review.scope,{accepted_inputs:58,pending_inputs:2,new_modules:1,endpoints:1,total_nodes:61,project_edges:98,standard_edges:5}));
 const closure=JSON.parse(files["reference/EXACT_SOURCE_CLOSURE.json"]),graph=E.expected_graph;
 check("graph.exact_prospective_binding",same(graph,closure.graph)&&closure.currently_genuine_accepted_inputs===59&&closure.total_nodes===61&&closure.project_edges===98&&closure.standard_edges===5);
 const without=JSON.parse(JSON.stringify(graph));delete without[target.module];
 check("graph.exact_one_new_source_extension",same(without,old.expected_graph)&&same(graph[target.module],target.source_imports));
 const nodes=Object.keys(graph),edges=Object.values(graph).flat(),seen=new Set();function visit(n){if(seen.has(n)||!Object.hasOwn(graph,n))return;seen.add(n);graph[n].forEach(visit);}visit(target.module);
 check("graph.actual61_98_5_counts",nodes.length===61&&edges.filter(n=>n.startsWith("P196.")).length===98&&edges.filter(n=>n==="Std").length===5&&seen.size===61);
 check("graph.no_unknown_project_import",edges.every(n=>n==="Std"||Object.hasOwn(graph,n)));
 check("graph.native_pinning_pending",E.closure.exact_pinned_graph===false&&E.closure.phase==="PROSPECTIVE_SOURCE_GRAPH_CASE_NATIVE_ADMISSION_PENDING");
 check("projection.exact_nine_paths",projection.expected_paths.length===9&&new Set(projection.expected_paths).size===9&&same([...projection.expected_paths].sort(),E.compact_decoder.expected_projection.paths));
 check("projection.source_audit_exact",same(projection.source,{bytes:target.source_bytes,sha256:target.source_sha256})&&same(projection.audit,{bytes:target.audit_bytes,sha256:target.audit_sha256}));
 check("projection.bounds_unchanged",same([projection.raw_bytes_limit,projection.compressed_bytes_limit,projection.chunk_bytes],[16777216,4194304,24576])&&same([E.compact_decoder.expected_projection.raw_bound,E.compact_decoder.expected_projection.compressed_bound,E.compact_decoder.expected_projection.chunk_bound],[16777216,4194304,24576]));
 check("projection.actual_fields_pending",projection.native_head===null&&projection.native_run===null&&projection.native_job===null&&projection.object===null);
 check("decoder.exact_reviewed_bytes",H.fingerprint(files["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 for(const k of ["limits","toolchain","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","expected_restore_source_mode","expected_restore_object_mode"])check("unchanged:"+k,same(E[k],old[k]));
 const nb=JSON.parse(files["reference/NATIVE_UNIT_BOUNDARY.json"]),code=files["reference/run_gate.py"],i=code.indexOf(nb.start_marker),j=code.indexOf(nb.following_marker,i+nb.start_marker.length),unit=code.slice(i,j);
 check("native3921.exact_text_only",i>=0&&j>i&&H.fingerprint(unit).bytes===3921&&H.fingerprint(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("current_handoff60_literal_known",code.includes('files["ACCEPTED60_HANDOFF.json"]')&&current.includes('active.files["ACCEPTED60_HANDOFF.json"]'));
 const pin=JSON.parse(files["reference/gate_pins.json"]),admission=JSON.parse(files["reference/CASE59_ADMISSION_BINDING.json"]);
 check("blocked_gate.disabled",pin.enabled===false&&pin.activation_blockers.includes("genuine_Case_Root_native_admission_pending")&&pin.activation_blockers.includes("genuine_current_controls_pending"));
 check("blocked_gate.no_accepted60_manifest",pin.closure.file===null&&pin.closure.sha256===null&&pin.closure.current_authenticated_input_count===59&&pin.closure.expected_import_count===60);
 check("pending.Case_admission_object_provider",admission.resolved===false&&admission.root_admission===null&&admission.object===null&&admission.provider_records===null);
 check("pending.current_context",E.candidate===null&&E.expected_snapshot===null&&E.accepted_imports_sha256===null&&E.authority.supplier_native_admission===null&&E.authority.current_control_review===null&&E.authority.activation===null&&E.export_omission_expectation===null);
 check("pending.actual_context_allnull",Object.values(E.actual).every(v=>v===null));
 check("pending.template_all_actual_null",Object.values(template.actual).every(v=>v===null)&&Object.values(template.required_current_resolution).every(v=>v===null));
 check("pending.phase_and_schema",template.phase==="BLOCKED_PREPARATION_NO_CURRENT_NATIVE_AUTHORITY"&&schema.status==="BLOCKED_AWAITING_CASE59_ADMISSION_AND_FINAL_TWENTIETH60_CONTEXT"&&schema.original_verifier_executed===false);
 const binding=JSON.parse(files["ACTUAL_SELECTED_INPUT_BINDINGS.json"]);
 check("inputs.complete18_current_selected",binding.selected_complete_bodies.length===18);
 for(const r of binding.selected_complete_bodies){const s=files["reference/"+r.path],p=H.fingerprint(s);check("input.whole:"+r.path,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&r.actual_git.sha===r.git_blob_sha1&&r.actual_git.size===r.bytes&&r.actual_git.mode===r.mode);}
 const attachment=JSON.parse(files["ACTUAL_PATH_ATTACHMENT.json"]);
 check("attachment.raw_head_and_tree",attachment.root_commit.sha==="71de5542ca77ad63a2b02209901631d47ef8ca0a"&&attachment.root_commit.tree.sha===attachment.spine[0].sha);
 for(let n=0;n<attachment.spine.length;n++){const s=attachment.spine[n];check("attachment.hash:"+n,H.hashEntries(s.entries,H)===s.sha);check("attachment.child:"+n,s.entries.some(r=>r.path===s.segment&&r.type==="tree"&&r.sha===s.next)&&(n===attachment.spine.length-1?s.next===attachment.packet_tree:s.next===attachment.spine[n+1].sha));}
 check("attachment.exact_packet",attachment.packet_tree==="a21d454d6af42cde1c9e2bb566fd5fad5265d2bd"&&binding.packet_tree===attachment.packet_tree);
 const failed=checks.filter(c=>!c.passed);
 return {schema:1,status:failed.length?"REJECTED_TWENTIETH60_ORIGINAL_DATA_PREPARATION":"PASS_BOUNDED_TWENTIETH60_ORIGINAL_DATA_PREPARATION_PENDING_CASE_ADMISSION",check_count:checks.length,failed,checks,original_verifier_executed:false,decoder_executed:false,old_original_suites_repeated:false,original_endpoint_requests:0,project_processes_executed:0,native_acceptance:false};
}
