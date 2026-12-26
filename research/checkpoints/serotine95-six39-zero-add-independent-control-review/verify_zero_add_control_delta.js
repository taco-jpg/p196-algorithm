function verifyZeroAddControlDelta(F, digestText) {
  const checks = [];
  const C = (name, pass, evidence) => checks.push({name, pass: pass === true, ...(evidence === undefined ? {} : {evidence})});
  const stable = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
    Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" :
    "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}";
  const same = (a,b) => stable(a) === stable(b);
  const canon = x => stable(x).replace(/[\u007f-\uffff]/g, c => "\\u" + c.charCodeAt(0).toString(16).padStart(4,"0"));
  const clone = x => JSON.parse(JSON.stringify(x));
  const J = k => JSON.parse(F[k].content);
  const count = (s,t) => s.split(t).length - 1;
  const full = (name, f, p) => {
    const actual = digestText(f.content);
    C(name, actual.bytes === p.bytes && actual.sha256 === p.sha256 &&
      actual.git_blob === (p.git_blob || p.git_blob_sha1) && f.sha === actual.git_blob, actual);
    return actual;
  };
  const diff = (a,b,path=[]) => {
    if (same(a,b)) return [];
    if (a === null || b === null || typeof a !== "object" || typeof b !== "object" || Array.isArray(a) !== Array.isArray(b))
      return [{path, before:a, after:b}];
    return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k => diff(a[k],b[k],path.concat(k)));
  };
  const before = J("baseline_scope"), scope = J("scope"), bc = J("baseline_contract"),
    cc = J("core_contract"), contract = J("contract"), delta = J("delta"), prep = J("preparation"),
    baseline = J("baseline_review"), peer = J("source_review_origin"), failure = J("failure");
  C("fixed_retired_baseline", F.config.baseline === "3a7a814acbbe89da245692dd6fa819a117242202" && delta.baseline_commit === F.config.baseline);
  C("baseline_review_is_exact_317_check_report", baseline.reviewed_commit === "d49ffa44d2c4928bbda26e1acb601d924c393ff0" &&
    baseline.status === "CONTROL_SOURCE_PASS_NATIVE_PENDING" && baseline.checks_passed === 317 &&
    baseline.checks_failed === 0 && same(baseline.blockers,[]));
  full("genuine_published_baseline_report", F.baseline_review, {
    bytes:45750,sha256:"0c0e6b3a5d7aab376e0446328720581e0e2b9941a7d79ffb3b3fa15cb462d176",
    git_blob:"25479db3190668c7e28db39159aa5ab12e7d10ea"});
  C("retirement_changed_only_scope_and_failure_evidence",
    F.prior_to_baseline.files.length === 4 && F.prior_to_baseline.files.every(x =>
      x.filename === F.config.prefix + "/scope.json" ||
      x.filename.startsWith(F.config.prefix + "/evidence/run-51887589788-1/")));
  full("retired_controller_matches_genuine_baseline", F.old_controller, baseline.controller);
  const oldDescriptor = delta.controller.before_descriptor, newDescriptor = contract.target_descriptor_sha256;
  C("baseline_descriptor_authentic", oldDescriptor === baseline.target_descriptor_sha256 &&
    digestText(canon(before.targets)).sha256 === oldDescriptor);
  C("current_descriptor_derived_from_all_actual_targets", digestText(canon(scope.targets)).sha256 === newDescriptor);
  C("delta_current_descriptor_matches_contract", delta.controller.after_descriptor === newDescriptor);
  const beforeLiteral = 'TARGET_DESCRIPTOR_SHA="' + oldDescriptor + '"';
  const afterLiteral = 'TARGET_DESCRIPTOR_SHA="' + newDescriptor + '"';
  C("one_unique_controller_literal", count(F.old_controller.content,beforeLiteral) === 1 &&
    count(F.controller.content,afterLiteral) === 1);
  C("entire_controller_forward_reconstruction", F.old_controller.content.replace(beforeLiteral,afterLiteral) === F.controller.content);
  C("entire_controller_inverse_reconstruction", F.controller.content.replace(afterLiteral,beforeLiteral) === F.old_controller.content);
  C("controller_change_before_runtime_functions",
    F.old_controller.content.indexOf(beforeLiteral) < F.old_controller.content.indexOf("\ndef sha("));
  const regions = s => {
    const m = [...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];
    return m.map((x,i) => ({name:x[1],text:s.slice(x.index,m[i+1]?.index ?? s.length)}));
  };
  const oldRegions = regions(F.old_controller.content), newRegions = regions(F.controller.content);
  C("same_all_27_executable_regions", oldRegions.length === 27 &&
    same(oldRegions.map(x=>x.name),newRegions.map(x=>x.name)));
  for (let i=0;i<oldRegions.length;i++)
    C("unchanged_runtime_region_" + oldRegions[i].name, oldRegions[i].text === newRegions[i]?.text);
  C("whole_executable_suffix_identical",
    F.old_controller.content.slice(F.old_controller.content.indexOf("\ndef sha(")) ===
    F.controller.content.slice(F.controller.content.indexOf("\ndef sha(")));
  const native = newRegions.find(x=>x.name==="NativeGate").text;
  C("seven_native_methods_preserved", [...native.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].length === 7 &&
    native === oldRegions.find(x=>x.name==="NativeGate").text);
  C("two_signal_closures_preserved",
    same([...native.matchAll(/^ {8,}def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(x=>x[1]),["kill_group","interrupt"]));
  C("same_strict_flags_and_limits", F.controller.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]') &&
    F.controller.content.includes("CAP=8*1024**3\nBUDGET=1200"));
  C("all_input_pin_dictionary_bytes_unchanged",
    F.old_controller.content.slice(F.old_controller.content.indexOf("INPUT_PINS="),F.old_controller.content.indexOf("\nCONTROL_PATHS=")) ===
    F.controller.content.slice(F.controller.content.indexOf("INPUT_PINS="),F.controller.content.indexOf("\nCONTROL_PATHS=")));
  C("all_evidence_and_executable_file_lists_unchanged",
    F.old_controller.content.slice(F.old_controller.content.indexOf("CONTROL_PATHS="),F.old_controller.content.indexOf("\ndef sha(")) ===
    F.controller.content.slice(F.controller.content.indexOf("CONTROL_PATHS="),F.controller.content.indexOf("\ndef sha(")));
  for (const [role,p] of Object.entries(contract.roles)) {
    const file = role === "controller" ? F.controller : F.roles[role];
    full("actual_current_role_" + role,file,p);
    if (role !== "controller") {
      C("unchanged_genuine_baseline_role_" + role, same(p,baseline[role]) && same(p,bc.roles[role]));
      C("no_git_change_to_role_" + role, !F.baseline_to_current.files.some(x=>x.filename===p.path));
    }
  }
  C("source_scope_before_is_actual_baseline", same(delta.scope_before,before) &&
    JSON.stringify(delta.scope_before,null,2)+"\n" === F.baseline_scope.content);
  C("source_scope_after_is_actual_current", same(delta.scope_after,scope) &&
    JSON.stringify(delta.scope_after,null,2)+"\n" === F.scope.content);
  C("contract_before_is_actual_baseline", same(delta.contract_before,bc) &&
    JSON.stringify(delta.contract_before,null,2)+"\n" === F.baseline_contract.content);
  C("contract_after_is_actual_core_contract", same(delta.contract_after,cc) &&
    JSON.stringify(delta.contract_after,null,2)+"\n" === F.core_contract.content);
  const scopePaths = diff(before,scope);
  const allowedScope = [
    "status","source_commit","activation_base","root_control_review","independent_control_review",
    "targets.0.source_origin_commit","targets.0.source_origin_path","targets.0.source_bytes",
    "targets.0.source_sha256","targets.0.source_git_blob",
    "targets.0.audit_origin_commit","targets.0.audit_origin_path",
    "targets.0.original_source_review.commit","targets.0.original_source_review.path",
    "targets.0.original_source_review.bytes","targets.0.original_source_review.sha256",
    "targets.0.original_source_review.git_blob"
  ].sort();
  C("exact_17_scope_paths_after_review_correction",
    same(scopePaths.map(x=>x.path.join(".")).sort(),allowedScope),scopePaths.map(x=>x.path.join(".")));
  const contractPaths = diff(bc,cc), finalMetadata = diff(cc,contract);
  const allowedContract = new Set([
    "purpose","target_descriptor_sha256","roles.controller.sha256","roles.controller.git_blob",
    "latest_original_failure.commit","latest_original_failure.path","latest_original_failure.run_id",
    "latest_original_failure.job_id","latest_original_failure.compiler_elapsed_seconds","latest_original_failure.status",
    "baseline_control_reviews.root.commit","baseline_control_reviews.root.path","baseline_control_reviews.root.bytes",
    "baseline_control_reviews.root.sha256","baseline_control_reviews.root.git_blob",
    "baseline_control_reviews.independent.commit","baseline_control_reviews.independent.path",
    "baseline_control_reviews.independent.bytes","baseline_control_reviews.independent.sha256",
    "baseline_control_reviews.independent.git_blob","baseline_control_reviews.qualification",
    "source_repair.paired_commit","source_repair.source_packet","zero_add_source_review",
    "reviewed_commit","required_reviewed_commit","source_snapshot"
  ]);
  C("contract_only_current_bindings_and_documentary_updates",
    contractPaths.every(x=>allowedContract.has(x.path.join("."))),contractPaths.map(x=>x.path.join(".")));
  C("final_contract_only_snapshot_binding",
    finalMetadata.every(x=>["reviewed_commit","required_reviewed_commit","source_snapshot"].includes(x.path.join("."))),
    finalMetadata.map(x=>x.path.join(".")));
  C("actual_final_reviewed_snapshot_binding",
    contract.reviewed_commit === F.config.reviewed && contract.required_reviewed_commit === F.config.reviewed &&
    contract.source_snapshot === F.config.reviewed && prep.reviewed_commit === F.config.reviewed &&
    prep.source_snapshot === F.config.reviewed);
  C("schema_status_and_seven_required_flags_unchanged",
    contract.required_schema === "p196-width21-incoming-classification-counterexample-control-review-v1" &&
    contract.required_status === "CONTROL_SOURCE_PASS_NATIVE_PENDING" &&
    same(contract.required_true,bc.required_true) && contract.required_true.length===7);
  C("same_six_modules_and_39_endpoints", scope.targets.length===6 &&
    same(scope.targets.map(x=>x.module),before.targets.map(x=>x.module)) &&
    scope.targets.flatMap(x=>x.endpoints).length===39 &&
    same(scope.targets.flatMap(x=>x.endpoints),before.targets.flatMap(x=>x.endpoints)));
  C("same_fixed_counts_6_39_18_15",scope.new_module_count===6 && scope.new_endpoint_count===39 &&
    scope.new_native_stages===18 && scope.old_module_count===15 &&
    same(contract.counts,{new_module_count:6,new_endpoint_count:39,new_native_stages:18,old_module_count:15}));
  for (let i=1;i<6;i++) C("unchanged_other_target_"+i,same(scope.targets[i],before.targets[i]));
  C("same_complete_phase_schedule",same(scope.phase_schedule,before.phase_schedule) &&
    scope.phase_schedule.length===6 && scope.phase_schedule.every(x=>same(x.stages,["compile","replay","audit"])));
  C("unfrozen_current_preparation",scope.status==="UNFROZEN" &&
    ["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
  C("zero_old_native_and_ledger_work",
    ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","accepted_dependency_native_calls"].every(k=>scope[k]===0));
  const project = JSON.parse(F.roles.project_closure.content);
  C("all_15_original_modules_and_no_reexecution",project.old_module_count===15 &&
    project.old_modules.length===15 && project.native_reexecution_of_old===0 && project.partial_object_count===0);
  C("all_restoration_paths_unchanged_in_git",
    F.baseline_to_current.files.every(x=>!/(restore_|\/continuation\/|\/INTAKE|LEGACY_IMPORTS|PROJECT_CLOSURE|original.*binding|ORIGINAL_GIT_BINDINGS)/.test(x.filename)));
  const t=scope.targets[0], reviewPin=t.original_source_review;
  full("current_source_copy",F.source,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  full("current_source_origin",F.source_origin,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  C("complete_source_origin_copy_identity",F.source.content===F.source_origin.content);
  full("current_full_audit",F.audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
  full("current_full_audit_origin",F.audit_origin,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
  C("complete_audit_origin_copy_identity",F.audit.content===F.audit_origin.content);
  C("all_audit_bytes_retained_from_baseline",t.audit_bytes===before.targets[0].audit_bytes &&
    t.audit_sha256===before.targets[0].audit_sha256 && t.audit_git_blob===before.targets[0].audit_git_blob &&
    !F.baseline_to_current.files.some(x=>x.filename===t.audit_path));
  full("genuine_current_peer_origin",F.source_review_origin,reviewPin);
  full("genuine_current_peer_gate_copy",F.local_peer,reviewPin);
  C("peer_complete_origin_copy_identity",F.source_review_origin.content===F.local_peer.content);
  C("genuine_current_peer_standard_pass",peer.schema==="p196-independent-source-api-review-v1" &&
    peer.status==="SOURCE_API_PASS_NATIVE_PENDING" && peer.checks_passed===89 && peer.checks_failed===0 &&
    peer.blockers.length===0 && peer.native_acceptance===false &&
    peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
  C("source_peer_module_endpoint_snapshot_binding",peer.reviewed_commit===t.source_origin_commit &&
    peer.reviewed_commit==="17325fc5c8b3962d72e79c5c621028b0779072ef" && peer.module===t.module &&
    same(peer.endpoints,t.endpoints));
  for (const role of ["source","audit"]) {
    const entry=peer[role];
    C("preflight_exact_"+role+"_origin_commit",entry.commit===t[role+"_origin_commit"]);
    C("preflight_exact_"+role+"_origin_path",entry.path===t[role+"_origin_path"]);
    C("preflight_exact_"+role+"_byte_binding",entry.bytes===t[role+"_bytes"] &&
      entry.sha256===t[role+"_sha256"] && entry.git_blob_sha1===t[role+"_git_blob"]);
  }
  C("fixed_genuine_zero_add_peer_locator",reviewPin.commit==="0ce3cdb5a9f30fdc59b36332a7cb170c11171e15" &&
    reviewPin.sha256==="4d3f57f1564312983d27f2981c69805cb856fe05c90b7b0f61ac445f91077c53");
  const sourcePatch=peer.whole_source_delta.patch;
  C("sole_private_source_insertion_has_exact_full_inverse",
    count(F.old_source.content,sourcePatch.before)===1 && count(F.source.content,sourcePatch.after)===1 &&
    F.old_source.content.replace(sourcePatch.before,sourcePatch.after)===F.source.content &&
    F.source.content.replace(sourcePatch.after,sourcePatch.before)===F.old_source.content);
  const decls=s=>{
    const m=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)\b/gm)];
    return m.map((x,i)=>({private:!!x[1],name:x[2],text:s.slice(x.index,m[i+1]?.index??s.length)}));
  };
  const od=decls(F.old_source.content),nd=decls(F.source.content);
  const changedDecls=nd.filter((x,i)=>x.text!==od[i]?.text);
  C("one_named_private_declaration_changed",changedDecls.length===1 && changedDecls[0].private &&
    changedDecls[0].name==="four_step_head749_nine_nine_uniform_tenth_profile_of_rows");
  C("all_20_public_declarations_byte_identical",
    same(od.filter(x=>!x.private),nd.filter(x=>!x.private)) && nd.filter(x=>!x.private).length===20);
  const sourceTypes={}, auditTypes={};
  for (const m of F.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))
    sourceTypes[t.module+"."+m[1]]=F.source.content.slice(m.index+m[0].length,F.source.content.indexOf(":=",m.index+m[0].length)).trim();
  const ex=[...F.audit.content.matchAll(/^example\b/gm)];
  for(let i=0;i<ex.length;i++)
    auditTypes[t.endpoints[i]]=F.audit.content.slice(ex[i].index+ex[i][0].length,F.audit.content.indexOf(":=",ex[i].index+ex[i][0].length)).trim();
  C("all_full_source_and_audit_type_maps_match",ex.length===20 && same(sourceTypes,auditTypes) &&
    same(peer.full_public_types,sourceTypes) && same(peer.full_expanded_types,auditTypes));
  C("public_import_options_and_axiom_queries_unchanged",
    same(F.old_source.content.split("\n").filter(x=>/^(import |open |namespace |end |set_option |#print axioms )/.test(x)),
      F.source.content.split("\n").filter(x=>/^(import |open |namespace |end |set_option |#print axioms )/.test(x))));
  C("same_preflight_enforces_both_origin_fields",F.controller.content.includes('assert entry["commit"]==target[role+"_origin_commit"]') &&
    F.controller.content.includes('assert entry["path"]==target[role+"_origin_path"]'));
  C("actual_failure_has_no_accepted_objects",failure.run_id===51887589788 && failure.job_id===160421237186 &&
    failure.status==="ORIGINAL_FAILURE_NO_ACCEPTANCE" && failure.all_six_target_objects_absent===true &&
    failure.failed_axiom_prints_not_acceptance===true && failure.unchanged_rerun_authorized===false);
  C("no_active_workflow_or_unrelated_paths_changed",
    F.baseline_to_current.files.every(x=>x.filename.startsWith(F.config.prefix+"/")) &&
    !F.baseline_to_current.files.some(x=>x.filename.startsWith(".github/workflows/")));
  C("current_to_final_only_contract_and_preparation_metadata",
    F.current_to_final.files.every(x=>x.filename===F.config.prefix+"/CONTROL_REVIEW_CONTRACT.json" ||
      x.filename===F.config.prefix+"/ZERO_ADD_PREPARATION.json" ||
      x.filename===F.config.prefix+"/ZERO_ADD_AUDIT_PROVENANCE_CORRECTION.json" ||
      x.filename===F.config.prefix+"/ZERO_ADD_ALIGNED_READBACK.json"));
  const supersededScope=JSON.parse(F.superseded_scope.content);
  const correctionPaths=diff(supersededScope,scope).map(x=>x.path.join(".")).sort();
  C("correction_exactly_two_audit_provenance_fields",
    same(correctionPaths,["targets.0.audit_origin_commit","targets.0.audit_origin_path"]),correctionPaths);
  C("corrected_descriptor_matches_independently_predicted_value",
    contract.target_descriptor_sha256==="966198a925690e6daef87be7bce9b391c8eba0dfbccda0d5086f7ded6545e4c2");
  C("corrected_controller_matches_independently_predicted_pin",
    digestText(F.controller.content).sha256==="cac53b5014b878ba0fedacf445923cc2fc1e1675db44c5c580c2e95bbc64f3d4" &&
    F.controller.sha==="488149bf3a1d0666f4e4e58b6407be0b11bc4b06");
  C("corrected_scope_matches_independently_predicted_pin",
    digestText(F.scope.content).sha256==="4d53fde297310881d6399491d5187da71a7ab0129a6ebc7b0ccf8157ac955045" &&
    F.scope.sha==="40597bf4554d06a5318706e5a72ae92438a753c2");
  C("corrected_core_descends_from_superseded_preparation",
    F.core_git.sha===F.config.reviewed && F.core_git.parents.length===1 &&
    F.core_git.parents[0].sha==="b60ade69f6b28b5a571b8bf1c79f99ff439090d0");
  C("final_binding_is_direct_child_of_corrected_core",
    F.final_git.sha===F.config.final && F.final_git.parents.length===1 &&
    F.final_git.parents[0].sha===F.config.reviewed);
  C("source_and_peer_blobs_match_actual_corrected_git_tree",
    F.baseline_to_current.files.find(x=>x.filename===t.source_path)?.sha===F.source.sha &&
    F.baseline_to_current.files.find(x=>x.filename===F.config.prefix+"/"+reviewPin.local_file)?.sha===F.local_peer.sha);
  const correction=JSON.parse(F.correction.content);
  C("author_correction_records_exact_obstruction_and_no_native_attempt",
    correction.before.audit_origin_commit===supersededScope.targets[0].audit_origin_commit &&
    correction.before.audit_origin_path===supersededScope.targets[0].audit_origin_path &&
    correction.after.audit_origin_commit===t.audit_origin_commit &&
    correction.after.audit_origin_path===t.audit_origin_path &&
    correction.found_by==="/root/incoming_repair_gate" && correction.native_attempts_on_superseded_packet===0);
  const rb=JSON.parse(F.aligned_readback.content);
  C("five_actual_core_readbacks_bind_current_files",
    rb.core_commit===F.config.reviewed && rb.core_tree===F.core_git.tree.sha &&
    rb.readbacks.length===5 && rb.readbacks.every(x=>x.exact===true &&
      [F.scope,F.controller,F.core_contract,F.delta,F.correction].some(f=>f.sha===x.sha && f.content.length===x.chars)));
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-six39-zero-add-independent-executed-checks-v1",
    status:failed.length?"CONTROL_SOURCE_BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",
    reviewed_commit:F.config.reviewed,complete_preparation:F.config.final,
    passed:checks.length-failed.length,failed:failed.length,checks,
    scope_paths:scopePaths,core_contract_paths:contractPaths,final_contract_paths:finalMetadata,
    runtime_regions:newRegions.map(x=>({name:x.name,...digestText(x.text)})),
    source_patch:sourcePatch,
    original_job_log_requests:0,original_artifact_payload_requests:0,
    native_commands:0,accepted_proof_reexecutions:0,source_mathematical_reproofs:0,
    original196_status:"UNRESOLVED"
  };
}
