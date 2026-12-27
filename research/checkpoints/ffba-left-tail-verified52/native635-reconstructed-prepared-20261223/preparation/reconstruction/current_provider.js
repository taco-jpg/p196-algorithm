
const H=Function(load("native635_helpers_code")+load("native635_reconstruction_helpers")+";return {identity,need,cp,jtext,lineInverse};")();
const S=load("native635_reconstruction_scope"),oldSpec=JSON.parse(load("native635_baseline_spec")),artifact=JSON.parse(load("native635_baseline_artifacts634")).artifacts[0];
H.need(artifact.id===S.original.artifact&&artifact.size_in_bytes===S.original.artifact_bytes&&artifact.digest==="sha256:"+S.original.artifact_sha256,"Exact artifact metadata");
const inputs={
 "core648.json":load("native635_baseline_core648"),
 "original634_acceptance.json":load("native635_baseline_acceptance648"),
 "retained_artifact_metadata.json":load("native635_baseline_artifacts634"),
 "original634_target_plan.json":load("native635_baseline_plan"),
 "prior_selected310_pairs.json":load("native635_baseline_selected310"),
 "prior_copy633_spec.json":load("native635_baseline_spec"),
 "selected313_pairs.json":load("native635_selected_text"),
 "historical_inventory_downloader.py":load("native635_baseline_downloader"),
 "evidence/original_workflow.yml.txt":load("native635_baseline_workflow"),
 "evidence/original_run_new_targets.py.txt":load("native635_baseline_harness"),
 "evidence/original_restore_runtime36.py.txt":load("native635_baseline_runtime"),
 "evidence/original_candidate_binding.json":load("native635_baseline_actual634"),
 "history/copy_original633_selected310.py":load("native635_baseline_provider"),
 "adopted_peers/native634_cap_full_review.json":load("native635_baseline_cap634_report"),
 "adopted_peers/native634_root_gate.json":load("native635_baseline_root634_report"),
 "root_authority/ROOT_SCOPE.json":load("native635_root_scope_published_text"),
 "root_authority/accepted313_closure.json":load("native635_closure_text")
};
const authorization={
 schema:"p196-original634-exact-transport-authorization/v1",status:"INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED",
 authority:"Root authorized fixed native635 continuation from exact original634 artifact. Preserve the artifact-specific enclosing-size expansion rule, all member/type/path/copy checks and native guards. No acquisition or execution during preparation.",
 artifact_id:S.original.artifact,artifact_bytes:S.original.artifact_bytes,artifact_sha256:S.original.artifact_sha256,
 max_expanded_member_bytes:S.original.artifact_bytes,max_members:10000,proof_member_max_bytes:67108864,
 selected_pairs:313,selected_pair_bytes:S.copy.proof_bytes,selected_member_bodies:627,selected_total_bytes:S.copy.total_selected_bytes,
 proof_guards_unchanged:JSON.parse(load("native635_baseline_plan")).resources,
 upload_only_rule:"Advance only the existing exact enclosing-ZIP exclusion to the new provider destination; retain all copied inputs, runtime ZIP, controls and complete/partial evidence. No deletion."
};
inputs["transport_bound_authorization.json"]=H.jtext(authorization);
const runtime=H.cp(oldSpec.auxiliary_runtime_archive);runtime.archive_suffix=S.original.runtime_suffix;runtime.original_absolute_path="/home/runner/work/_temp/"+S.original.runtime_suffix;
const spec={
 schema:"p196-original634-selected313-byte-provider-spec/v1",status:"INACTIVE_METADATA_ONLY_NOT_EXECUTED",
 artifact:{id:S.original.artifact,size_in_bytes:S.original.artifact_bytes,sha256:S.original.artifact_sha256,workflow_run:artifact.workflow_run},
 authority:{accepted_count:648,core_sha256:H.identity(inputs["core648.json"]).sha256,accepted_publication:S.base.commit},
 original:{run:S.original.run,job:S.original.job,attempt:1,head:S.original.candidate,tree:S.original.tree,original_log_acquisition:"PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER",acceptance_sha256:H.identity(inputs["original634_acceptance.json"]).sha256,successful_prefix_ordinals:[646,647,648],failed_target_position:4,no_failed_target_object_selected:true},
 selected_pairs:313,selected_source_object_members:626,selected_pair_bytes:S.copy.proof_bytes,
 selected_manifest:{path:"selected313_pairs.json",...H.identity(inputs["selected313_pairs.json"])},
 selected_groups:{ORIGINAL634_SELECTED310_INPUT:310,ORIGINAL634_ACCEPTED_PREFIX_TARGET:3},
 auxiliary_runtime_archive:runtime,selected_total_bytes:S.copy.total_selected_bytes,opened_member_body_limit:627,
 member_identity:{...H.cp(oldSpec.member_identity),reviewed_work_roots:[S.original.proof_suffix,S.original.runtime_suffix.split("/").slice(0,-1).join("/")],scope:"Only626 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened."},
 guards:{...H.cp(oldSpec.guards),max_archive_expanded_bytes:S.original.artifact_bytes,transport_disk_free_minimum_bytes:S.copy.min_free_bytes},
 explicit_transport_bound_delta:{
 prior_provider_sha256:H.identity(load("native635_baseline_provider")).sha256,
 prior_expanded_bytes:oldSpec.guards.max_archive_expanded_bytes,new_expanded_bytes:S.original.artifact_bytes,
 new_bound_equals_exact_enclosing_artifact_bytes:true,executed_upload_compression_level:0,
 authority:authorization.authority,authorization_file:"transport_bound_authorization.json",
 excluded_enclosing_original633_zip:{archive_suffix:"p196_native634_original633_copy310/P196_Original633_52027504426.zip",expected_bytes:1019885159,excluded_by_executed_upload:true,body_open_or_extraction_allowed:false},
 proof_guards:H.cp(oldSpec.explicit_transport_bound_delta.proof_guards)
 },
 input_pins:Object.fromEntries(Object.entries(inputs).map(([path,t])=>[path,H.identity(t)]))
};
const specText=H.jtext(spec),oldRecovered=load("native635_reconstructed_provider_prior_metadata"),source=oldRecovered.replace("c3280c5cfdb6df4e4f6140d1565b6b7c979b34e50169fb1b50ed9f781e0d2e60",H.identity(specText).sha256);
H.need(source!==oldRecovered&&H.lineInverse(oldRecovered,source).edits.length===1,"Only spec hash rebound after exact executable recovery");
const files={...inputs,"copy634_spec.json":specText,"copy_original634_selected313.py":source};
files["source_delta.json"]=H.jtext({
 schema:"p196-native635-provider-whole-line-delta/v1",status:"INACTIVE_STATIC_RECONSTRUCTION",
 baseline:{commit:S.original.candidate,source:H.identity(load("native635_baseline_provider"))},current:H.identity(source),
 line_inverse:H.lineInverse(load("native635_baseline_provider"),source),
 exact_prior_local_executable_recovery:H.identity(oldRecovered),reconstruction_metadata_rebind:H.lineInverse(oldRecovered,source),
 actual_changes:"Current648 authority and three exact accepted original634 prefix inputs;313 selection, original634 artifact/layout, bounded transport and custody labels. Whole-batch False stays literal. Copy/native control flow is unchanged.",
 unchanged_utility_names:["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"],
 runtime_source_suffix_is_historical_literal:S.original.runtime_suffix,subject_execution:false
});
files["README.md"]="# Original634 selected313 byte provider\n\nInactive copy-only reconstruction for one exact original634 artifact. Restore313 accepted648 source/object pairs and one unchanged runtime ZIP, opening only627 selected bodies. Enclosing and total-expanded limits are1022114576 bytes. Prefix/CRC discovery remains deferred to the authorized copy. No original log, nested enclosing archive, accepted proof or subject process was executed during preparation.\n";
store("native635_provider_files",files);store("native635_provider_spec",spec);store("native635_provider_source",source);
text({provider:H.identity(source),spec:H.identity(specText),files:Object.keys(files).length,prior_executable_exact:true,metadata_rebind_lines:1});
