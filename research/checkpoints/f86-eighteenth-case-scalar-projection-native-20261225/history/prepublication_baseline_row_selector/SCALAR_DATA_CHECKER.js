"use strict";
function verifyCaseScalarProjection59Gate(files,rows,H){
"use strict";
const rec=[],check=(id,ok)=>rec.push({id,pass:ok===true}),eq=(a,b)=>H.canon(a)===H.canon(b);
const J=p=>{if(typeof files[p]!=="string")throw Error("Missing DATA body: "+p);return JSON.parse(files[p]);};
const B=p=>{if(typeof files[p]!=="string")throw Error("Missing DATA body: "+p);return files[p];};
const id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode});
const count=(s,t)=>t?s.split(t).length-1:0;
const rowMap=new Map(rows.map(r=>[r.path,r]));
const recipe=J("SCALAR_DATA_INPUT_RECIPE.json");
check("recipe_unique_paths",new Set(recipe.paths).size===recipe.paths.length);
check("actual_row_paths_unique",rowMap.size===rows.length);
for(const p of recipe.paths){
 const binding=recipe.bindings[p],actual=H.fingerprint(B(p));
 check("whole_text:"+p,!!binding&&eq(id(actual),id(binding)));
 const row=rowMap.get(p);
 check("whole_text_git_row:"+p,!!row&&eq(id(actual),id(row)));
}
const code=B("run_gate.py"),workflow=B("WORKFLOW.yml");
const history="history/case59_context_timeout_actual/";
const oldCode=B(history+"run_gate.py"),oldWorkflow=B(history+"WORKFLOW.yml"),oldPins=J(history+"gate_pins.json");
const pins=J("SCALAR_PIN_PROJECTION.json"),limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
for(const [name,before,after] of [["CONTROLLER_DELTA.json",oldCode,code],["WORKFLOW_DELTA.json",oldWorkflow,workflow]]){
 const delta=J(name);
 check(name+":before_pin",eq(id(H.fingerprint(before)),id(delta.before)));
 check(name+":after_pin",eq(id(H.fingerprint(after)),id(delta.after)));
 let s=before;
 for(const g of delta.groups){check(name+":forward_count:"+g.id,count(s,g.before)===g.occurrences);s=s.split(g.before).join(g.after);}
 check(name+":whole_forward",s===after);
 for(const g of delta.groups.slice().reverse()){check(name+":inverse_count:"+g.id,count(s,g.after)===g.occurrences);s=s.split(g.after).join(g.before);}
 check(name+":whole_inverse",s===before);
}
check("exact_16_controller_groups",J("CONTROLLER_DELTA.json").groups.length===16);
check("exact_9_workflow_groups",J("WORKFLOW_DELTA.json").groups.length===9);
const scope={accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3};
check("inactive_scope",pins.enabled===false&&eq(pins.new_scope,scope));
check("one_current_review_blocker",eq(pins.activation_blockers,["CURRENT_GENUINE_CONTROL_REVIEW_PENDING"]));
check("unchanged_resource_limits",eq(pins.limits,limits)&&eq(pins.limits,oldPins.limits));
check("unchanged_runtime_descriptor",eq(pins.runtime,oldPins.runtime));
check("unchanged_toolchain",pins.toolchain===oldPins.toolchain&&pins.toolchain==="leanprover/lean4:v4.19.0");
const required=J("CONTROL_REVIEW_REQUIREMENTS.json"),pending=J("INDEPENDENT_CONTROL_REVIEW.json");
check("complete_current_row_count",rows.length===required.current_file_count&&required.pin_count===rows.length-1&&required.immutable_approval_count===rows.length-2);
check("current_control_review_pending",pending.status==="PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW"&&pending.approved===false&&pending.native_acceptance===null);
check("precise_required_control_status",required.required_status==="PASS_EIGHTEENTH_CASE_SCALAR_PROJECTION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&code.includes(JSON.stringify(required.required_status)));
check("no_source_authority_stop",code.includes("CURRENT_SOURCE_REVIEW_COMPLETE = True")&&!code.includes('need(False, "Current scalar-projection'));
const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
check("exact_claim_task",claim.taskId==="p196-r64-eighteenth-case-scalar-projection-native-59-1-1"&&claim.agentNumber===64&&claim.owner==="bowen");
check("exact_claim_fence",claim.fence===1&&pins.native_task_fence===1&&claim.status==="active"&&claim.resultEventId===null);
check("actual_claim_window",Number.isSafeInteger(claim.updatedAt)&&Number.isSafeInteger(claim.expiresAt)&&claim.expiresAt-claim.updatedAt===900000);
check("exact_issuance_snapshot",claim.updatedAt===1798364204533&&claim.expiresAt===1798365104533);
check("strict_fence_guards",code.includes('type(claim.get("fence")) is int and claim["fence"] == NATIVE_FENCE')&&code.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == NATIVE_FENCE'));
check("distinct_owned_route",pins.proposed_branch==="research/f86-eighteenth-case-scalar-projection-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eighteenth-case-scalar-projection-native-20261225.yml");
check("only_new_branch_trigger",workflow.includes(pins.proposed_branch)&&!workflow.includes("branches: [research/f86-eighteenth-case-context-pruning-native-20261225]"));
const span=(s,a,b)=>{const i=s.indexOf(a),j=b?s.indexOf(b,i):-1;if(i<0||(b&&j<0))throw Error("Missing exact unit "+a);return b?s.slice(i,j):s.slice(i);};
for(const [name,a,b]of [
 ["original_authority","def validate_reviewed_eighteenth58(","def validate_current_source_boundary("],
 ["restored_objects","def bind_restored(","def main("],
 ["native_main","def main(",null]
])check("unchanged_unit:"+name,span(code,a,b)===span(oldCode,a,b));
const unit=span(code,"        def stage(target, stage_name, command, new_object=None):","        need(len(record[\"targets\"]) == 1 and len(record[\"stages\"]) == 3");
check("native_unit_3921",H.fingerprint(unit).bytes===3921&&H.fingerprint(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
const manifestText=B("accepted_imports.json"),manifest=J("accepted_imports.json");
check("unchanged_59_input_manifest",H.fingerprint(manifestText).sha256===oldPins.files["accepted_imports.json"]&&manifest.imports.length===59&&new Set(manifest.imports.map(r=>r.module)).size===59);
check("accepted_proofs_restore_only",manifest.old_source_compilations===0&&manifest.old_replays===0);
const baseline=J("SCALAR_BASELINE_PRESERVATION.json");
check("baseline_actual_failure",baseline.baseline.head==="86e15a7ed775a4e9324c935e6a8ca48d071bf9ac"&&baseline.baseline.run===52083101003&&baseline.baseline.job===161044227106&&baseline.old_run_accepted_as_success===false);
check("baseline_no_acceptance",baseline.baseline.object===null&&baseline.baseline.admission===null);
check("baseline_complete_4106",baseline.rows.length===4106&&new Set(baseline.rows.map(r=>r.original_path)).size===4106);
check("all_4106_preserved_old_identities",baseline.rows.every(r=>{const cur=rowMap.get(r.current_path);return !!cur&&eq(id(cur),id(r));}));
check("old_packet_tree_exact",H.buildGitTree(baseline.rows.map(r=>({path:r.original_path,...id(r)})),H).sha==="79df7e03465e95fec7b89f2c670924b3cbed90ad");
const priorReview=J(history+"INDEPENDENT_CONTROL_REVIEW.json");
check("historical_genuine_control",H.fingerprint(B(history+"INDEPENDENT_CONTROL_REVIEW.json")).sha256==="12e692a7800de60b06a51813bde50de1ce64c96ef99e0d4fea449f4c4462f8c8"&&priorReview.native_acceptance===null&&eq(priorReview.approved_scope,scope)&&eq(priorReview.approved_limits,limits));
check("historical_control_not_current",priorReview.status!==required.required_status&&priorReview.status==="PASS_EIGHTEENTH_CASE_CONTEXT_PRUNING59_SOURCE_CONTROL_REVIEW_INACTIVE");
const target=J("TARGETS.json").targets[0],ep=J("ENDPOINTS.json").endpoints[0],source=B(target.source_file),audit=B(target.audit_file);
check("single_full_target",pins.targets.length===1&&eq(pins.targets,[target])&&J("ENDPOINTS.json").endpoints.length===1);
check("same_module_and_endpoint",target.module===oldPins.targets[0].module&&eq(target.endpoints,oldPins.targets[0].endpoints));
check("exact_repaired_source",H.fingerprint(source).bytes===99899&&H.fingerprint(source).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7");
check("unchanged_full_audit",H.fingerprint(audit).bytes===13914&&H.fingerprint(audit).sha256===oldPins.targets[0].audit_sha256);
const authority=pins.source_authorities[target.module],review=J(authority.file),bindings=J(authority.bindings_file);
check("actual_source_review_identity",H.fingerprint(B(authority.file)).sha256==="27549ab7cdcb326c242ab8f7d0b292e09a5e46696d4d72efe4c6bde07dfc9276"&&authority.review_commit==="ff9289c85543b7c981d1df0e3806e03d834065e9");
check("actual_four_key_main_candidate",eq(Object.keys(review.candidate).sort(),["commit","packet_tree","root","whole_tree"])&&eq(review.candidate,authority.bindings_candidate)&&review.candidate.commit==="a223cfcb0f566c413e8e4d089dd08f42aa564d7f");
check("actual_companion_candidate_string",bindings.schema===1&&bindings.current_candidate===review.candidate.commit&&bindings.root===review.candidate.root);
check("actual_companion_48_inputs",Array.isArray(bindings.complete_text_inputs)&&bindings.complete_text_inputs.length===48&&new Set(bindings.complete_text_inputs.map(r=>r.path)).size===48&&bindings.actual247_identity_map_file==="ACTUAL_GIT_INPUTS.json"&&bindings.historical_unselected_199_not_fresh_reads===true);
for(const role of ["source","audit"]){const entry=bindings.complete_text_inputs.find(r=>r.path===review[role].file);check("companion_exact_"+role,!!entry&&eq(id(entry),id(review[role])));}

check("actual_source_review_status_scope",review.schema===1&&review.status==="PASS_UNCOMPILED"&&eq(review.exact_source_scope,{new_modules:1,endpoints:1})&&review.native_acceptance===null&&review.new_object===null);
check("actual_source_review_static_counts",review.static_verification.check_count===1464&&review.static_verification.failed===0&&review.static_verification.author_checks_reproduced===549);
check("public_proof_qualification",review.public_statement_unchanged===true&&review.public_proof_changed===true&&review.entire_public_suffix_unchanged===false);
const marker="theorem "+target.endpoints[0].split(".").slice(-1)[0];
const st=source.split(marker)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
check("whole_public_types",st===ep.literal_type&&at===ep.audit_literal_type&&st===review.complete_source_type&&at===review.complete_literal_audit_type);
check("exact_full17_14_five",review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5);
check("no_extra_public_premises",eq(review.additional_public_premises,[])&&eq(ep.additional_public_premises,[]));
check("full_initial_lf_telescope",typeof review.public_telescope==="string"&&review.public_telescope.startsWith("\n")&&review.public_telescope===ep.public_telescope&&st.startsWith(ep.public_telescope)&&at.startsWith(ep.public_telescope));
const sourceDelta=J("SCALAR_SOURCE_DELTA.json");
check("27_scoped_source_proof_groups",sourceDelta.groups.length===27&&sourceDelta.existing_public_statement_unchanged===true&&sourceDelta.existing_declaration_headers_unchanged===44&&sourceDelta.resource_change===false&&sourceDelta.new_public_hypotheses.length===0);
check("public_omega_removed",sourceDelta.public_proof_omega_before===48&&sourceDelta.public_proof_omega_after===0&&sourceDelta.new_private_scalar_omega===9);
const sourceBindings=J("SOURCE_CURRENT_BINDINGS.json");
check("three_current_whole_grafts",sourceBindings.grafts.length===3&&eq(sourceBindings.source_authorities,pins.source_authorities)&&sourceBindings.native_acceptance===null);
for(const graft of sourceBindings.grafts){
 check("graft_tree:"+graft.prefix,H.buildGitTree(graft.rows,H).sha===graft.packet_tree&&graft.rows.length===graft.file_count);
 for(const r of graft.rows){const cur=rowMap.get(graft.prefix+"/"+r.path);check("graft_identity:"+graft.prefix+"/"+r.path,!!cur&&eq(id(cur),id(r)));}
}
const rootDescriptor=J("CURRENT_ROOT_SOURCE_AUTHORITY.json"),root=J(rootDescriptor.file);
check("whole_current_root_authentication",eq(id(H.fingerprint(B(rootDescriptor.file))),id(rootDescriptor.identity))&&rootDescriptor.commit===pins.root_current_source_authentication&&rootDescriptor.commit==="c6d9a34677281d485aa4c463891a9e193bb87335");
check("root_source_review_join",root.candidate.commit===review.candidate.commit&&root.genuine.commit===authority.review_commit&&root.genuine.main.sha256===H.fingerprint(B(authority.file)).sha256&&root.genuine.bindings.sha256===H.fingerprint(B(authority.bindings_file)).sha256);
for(const [k,v]of Object.entries(rootDescriptor.exact_top_level_fields))check("root_exact_schema:"+k,eq(root[k],v));
check("root_source_only",root.compiled===false&&root.native_acceptance===null&&root.approved_for_native===false&&root.public_statement_unchanged===true&&root.public_proof_changed===true&&root.entire_public_suffix_unchanged===false);
const closure=J("EXACT_SOURCE_CLOSURE.json");
check("unchanged_60_97_5_graph",closure.accepted_inputs===59&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3&&closure.total_nodes===60&&closure.project_edges===97&&closure.standard_edges===5&&H.fingerprint(B("EXACT_SOURCE_CLOSURE.json")).sha256===oldPins.files["EXACT_SOURCE_CLOSURE.json"]);
const projection=J("CURRENT_PROJECTION_CONTRACT.json"),oldProjection=J(history+"CURRENT_PROJECTION_CONTRACT.json"),contract=J("CURRENT_ORIGINAL_INPUT_CONTRACT.json");
check("nine_original_projection_paths",projection.expected_paths.length===9&&eq(projection.expected_paths.slice().sort(),oldProjection.expected_paths.slice().sort())&&eq(projection.expected_paths.slice().sort(),contract.exact_unchanged_interface.expected_paths.slice().sort()));
check("projection_source_audit_identities",projection.source.sha256===target.source_sha256&&projection.source.bytes===target.source_bytes&&projection.audit.sha256===target.audit_sha256&&projection.audit.bytes===target.audit_bytes);
check("projection_bounds_unchanged",projection.raw_total_bound===16777216&&projection.compressed_total_bound===4194304&&projection.chunk_bytes===24576&&projection.projection_schema==="p196-evidence-gzip-base64-v1");
check("sealed_original_before_projection",projection.projection_after_sealed_original_zip===true&&projection.original_archive_unmodified===true&&projection.projection_failure_preserves_artifact===true&&projection.new_proof_processes_from_projection===0);
check("unknown_new_attempt_identity",projection.run_id===null&&projection.job_id===null&&projection.head===null&&projection.object.sha256===null&&contract.new_route.actual_run===null&&contract.new_route.actual_head===null&&contract.new_route.actual_object===null&&contract.new_route.actual_admission===null);
check("same_upload_label",workflow.includes("f86-eighteenth-case-exclusion-${{ github.run_id }}-${{ github.run_attempt }}"));
check("twelve_current_code_files",required.code_files.length===12&&required.code_files.includes(history+"run_gate.py")&&Object.keys(required.approved_code_sha256).length===12);
for(const p of required.code_files)check("current_code_identity:"+p,!!rowMap.get(p)&&rowMap.get(p).sha256===required.approved_code_sha256[p]);
check("historical_code_body_preserved",required.approved_code_sha256[history+"run_gate.py"]===H.fingerprint(oldCode).sha256);
const failed=rec.filter(r=>!r.pass).length;
return {schema:1,status:failed?"FAIL_SCALAR_PROJECTION59_INACTIVE_AUTHOR_DATA":"PASS_SCALAR_PROJECTION59_INACTIVE_AUTHOR_DATA",scope,check_count:rec.length,failed,records:rec,execution:"Cloud JavaScript DATA only; no controller/helper/AST/Lean/native execution",historical_suites_reexecuted:false,current_native_acceptance:null};
}
