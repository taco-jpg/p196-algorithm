"use strict";
function verifyCase59CurrentPreparation(files,oldContext,oldVerifier,H){
 const j=p=>JSON.parse(files[p]),E=j("CONTEXT.json"),D=j("CONTEXT_BINDING_DELTA.json"),pin=j("reference/gate_pins.json"),control=j("authority/INDEPENDENT_CONTROL_REVIEW.json"),m=j("reference/accepted_imports.json"),graph=j("reference/EXACT_SOURCE_CLOSURE.json"),out=[];
 const ck=(id,pass)=>out.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=s=>H.fingerprint(s);
 ck("same-frozen-verifier",files["VERIFY_CASE59_ORIGINAL.js"]===oldVerifier&&fp(oldVerifier).bytes===21587&&fp(oldVerifier).sha256==="8e7d4766ae0ee7f52ede65ea8dac7b5e31159d5652df4248bda4e66a2df3e43b");
 ck("same-qualified-decoder",fp(files["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 ck("fixed-hash-helpers",fp(files["HASH_HELPERS.js"]).sha256==="47ea4d8503dd65e355977859a6d6c9a55151f4778d6da3f4434aa32959195960");
 ck("eight-context-binding-groups",D.operations.length===8);
 const a=JSON.parse(JSON.stringify(oldContext));
 for(const [i,x]of D.operations.entries()){ck("old-context:"+i,eq(a[x.key],x.before));a[x.key]=x.after;}
 ck("whole-context-forward",eq(a,E));
 for(const x of D.operations.slice().reverse())a[x.key]=x.before;
 ck("whole-context-inverse",eq(a,oldContext));
 ck("actual-fields-still-unknown",Object.values(E.actual).every(x=>x===null)&&E.authority.activation===null);
 ck("current-gate-bound",E.candidate==="37d2becedd6edf10264de8d01178f8a08c0bff0a"&&E.candidate_root==="research/checkpoints/f86-eighteenth-case-exclusion-native-20261225");
 ck("current-genuine-controls-bound",E.authority.current_control_review.commit==="c321ccebab63efcba54c352ef7743e0c1127a60f"&&E.authority.current_control_review.sha256===fp(files["authority/INDEPENDENT_CONTROL_REVIEW.json"]).sha256&&control.status==="PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&control.candidate.commit===E.candidate);
 ck("same-scope-and-limits",eq(E.scope,pin.new_scope)&&eq(E.limits,pin.limits)&&eq(control.approved_scope,E.scope)&&eq(control.approved_limits,E.limits));
 ck("inactive-native-gate",pin.enabled===false&&pin.activation_blockers.length===2&&E.authority.native_task_snapshot.snapshot_is_not_live_authority===true);
 ck("exact-manifest-hash",E.accepted_imports_sha256===fp(files["reference/accepted_imports.json"]).sha256&&pin.closure.sha256===E.accepted_imports_sha256&&m.imports.length===59);
 ck("exact-full-graph",E.closure.exact_pinned_graph===true&&eq(E.expected_graph,graph.graph)&&graph.total_nodes===60&&graph.project_edges===97&&graph.standard_edges===5);
 const snap=Object.fromEntries(m.imports.map(r=>[r.module.replaceAll(".","/")+".olean",r.object.sha256]));
 ck("complete59-object-map",Object.keys(snap).length===59&&eq(snap,E.expected_snapshot));
 for(const [p,h]of Object.entries(snap))ck("accepted-object:"+p,E.expected_snapshot[p]===h);
 ck("same-new-source-and-audit",eq(E.target,pin.targets[0])&&eq(E.endpoint,j("reference/ENDPOINTS.json").endpoints[0])&&E.target.source_bytes===96184&&E.target.audit_bytes===13914);
 ck("same-full17-14-five",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&eq(E.endpoint.additional_public_premises,[])&&E.endpoint.native_acceptance===null);
 for(const [p,b]of Object.entries(E.reference_bindings)){const actual=fp(files["reference/"+p]);ck("whole-reference:"+p,actual.bytes===b.bytes&&actual.sha256===b.sha256&&actual.git_blob_sha1===b.git_blob_sha1);}
 const cp=j("reference/CURRENT_PROJECTION_CONTRACT.json");
 ck("same-nine-path-projection",eq(E.compact_decoder.expected_projection.paths,cp.expected_paths)&&cp.expected_paths.length===9);
 ck("exact-source-projection-pin",eq(E.compact_decoder.expected_projection.bindings[cp.source.path],{bytes:cp.source.bytes,sha256:cp.source.sha256}));
 ck("exact-audit-projection-pin",eq(E.compact_decoder.expected_projection.bindings[cp.audit.path],{bytes:cp.audit.bytes,sha256:cp.audit.sha256}));
 ck("fixed-projection-bounds",E.compact_decoder.expected_projection.raw_bound===16777216&&E.compact_decoder.expected_projection.compressed_bound===4194304&&E.compact_decoder.expected_projection.chunk_bound===24576);
 ck("ten-exact-old-object-omissions",E.export_omission_expectation.length===10&&eq(E.export_omission_expectation,Object.keys(pin.files).filter(p=>p.endsWith(".olean")).map(p=>E.bootstrap+p).sort()));
 ck("runtime-unchanged",eq(E.runtime,pin.runtime)&&E.runtime.actual_runtime_entry_count===5151&&E.runtime.inventory_entry_count===5145&&E.runtime_symlink_mode_absence_paths.length===12);
 ck("source-history-not-rewritten",E.preparation_history.historical_source_scope.accepted_inputs===57&&E.preparation_history.historical_source_scope.pending_inputs===2&&E.preparation_history.current59_manifest_pending===false&&E.preparation_history.current_control_review_pending===false&&E.preparation_history.actual_case_evidence_available===false);
 ck("qualifications-phase-neutral",eq(E.qualifications,oldContext.qualifications)&&!E.qualifications.some(x=>x.includes("This is inactive DATA preparation")));
 const scope=j("CURRENT_PREPARATION_SCOPE.json");
 ck("preparation-only-no-evidence",scope.phase==="INACTIVE_DATA_PREPARATION"&&scope.actual_verifier_executed===false&&scope.current_original_evidence_supplied===false&&scope.native_acceptance===false&&scope.prior_original12254_reexecuted===false&&scope.decoder_suite_reexecuted===false);
 const tmpl=j("ROOT_INPUT_TEMPLATE.json");
 ck("input-template-empty-actual",["head","run_id","job_id","attempt","workflow_id","original_log_binding","active_pins_binding"].every(k=>tmpl.actual[k]===null)&&Object.values(tmpl.required_saved_originals).every(x=>x===null)&&tmpl.control_review_commit===E.authority.current_control_review.commit);
 return {schema:1,status:out.every(x=>x.pass)?"PASS_EXACT_CURRENT_CASE59_ORIGINAL_DATA_PREPARATION":"FAIL_EXACT_CURRENT_CASE59_ORIGINAL_DATA_PREPARATION",check_count:out.length,failed:out.filter(x=>!x.pass),records:out,phase:"INACTIVE_DATA_PREPARATION",actual_original_verifier_executed:false,decoder_suite_reexecuted:false,old12254_suite_reexecuted:false,native_acceptance:false,original_endpoint_requests:0,project_processes_executed:0};
}
