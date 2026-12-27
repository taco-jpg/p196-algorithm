(function composeNative640(i,H,P) {
const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x));
const old=i.previous,op=JSON.parse(old["target_plan.json"]),c=i.config,f={};
for(const [p,t] of Object.entries(old))if(!p.startsWith("author_evidence/")&&!["MANIFEST.json","BINDING.json"].includes(p))f[p]=t;
const opening=op.targets[0],even=op.targets[1],rid=H.id(i.repair);
delete f[opening.source_file];delete f["core654.json"];delete f["accepted320_closure.json"];delete f["provider_inputs/original637.json"];
Object.assign(f,{
[even.source_file]:i.repair,"core655.json":i.core,"accepted321_closure.json":i.closure,
"adopted_authority/current_native_acceptance.json":i.intake,
"root_authority/original639_artifact_metadata.json":i.artifact,
"root_authority/original639_terminal_checkpoint.json":i.intake,
"root_authority/base_commit_response.json":i.baseCommit,
"root_authority/base_workflow_contents_response.json":i.baseWorkflows,
"inherited_workflow_inventory.json":j(i.inventory),
"provider_inputs/original639.json":i.providerFiles["INPUT_MANIFEST.json"],
"adopted_peers/native639_cap2448_review.json":i.cap639Review,
"adopted_peers/native639_cap2448_binding.json":i.cap639Binding,
"adopted_peers/even_opening_432406_cap144_review.json":i.repairPeer.files["review.json"],
"adopted_peers/even_opening_432406_cap144_binding.json":i.repairPeer.files["BYTE_BINDING.json"],
"adopted_peers/even_opening_432406_cap144_COMPLETE_PEER_MAP.json":i.repairPeerText,
"repairs/even_opening_432406_exact_delta.json":i.repairPeer.files["history/author_delta.json"]});
f["root_authority/base_metadata_authentication.json"]=j({
schema:"p196-native640-base-metadata-authentication/v1",commit:c.control_base_commit,tree:c.control_base_tree,
actual_commit_response:H.id(i.baseCommit),actual_workflow_contents_response:H.id(i.baseWorkflows),workflow_count:71,
accepted655_publication:c.accepted_publication,accepted655_core:H.id(i.core),root_intake:H.id(i.intake),
inherited70_plus_executed639_verified:true,original_log_or_artifact_access:false,executor_calls:0});
f["history/original639_failure_metadata.json"]=j({
schema:"p196-native640-adopted-original639-prefix-and-failure/v1",
source:"Complete published Root original639 intake; no original endpoint acquisition by this author.",
root_intake:H.id(i.intake),publication:c.accepted_publication,executed_candidate:c.head,executed_tree:c.original_tree,
run:c.run,job:c.job,attempt:1,accepted_count_before:654,accepted_count_after:655,accepted_prefix:1,
accepted_module:opening.module,accepted_source:H.id(old[opening.source_file]),
accepted_object_sha256:c.accepted_object_sha256,accepted_object_bytes:c.accepted_object_bytes,
failed_module:even.module,failed_source:H.id(old[even.source_file]),failed_checker_started:false,later_unattempted:37,
original_console:"ROOT_ACQUIRED_ONCE_PERMANENTLY_CLOSED",author_original_acquisitions:0,no_accepted_reexecution:true});
f["provider_catalog.json"]=j({
schema:"p196-native640-single-provider-selected321/v1",historical_provider_authorities:{original639:655},current_tuple_authority:655,
union_pairs:321,selected_pairs:321,excluded_superset_modules:[],providers:{original639:i.selection},
join_rule:"Exactly321 current655 tuples in topological order: literal old320 plus accepted655. All copied from retained original639; accepted614 is already staged. Runtime is separate. No accepted build or replay."});
const target=cl(even);Object.assign(target,{source_sha256:rid.sha256,source_git_blob:rid.git_blob,source_bytes:rid.bytes});
target.source_review={
status:"COMPLETE_INDEPENDENT_SOURCE_DELTA_PEER_ADOPTED_NATIVE_PENDING",
path:"adopted_peers/even_opening_432406_cap144_review.json",...H.id(f["adopted_peers/even_opening_432406_cap144_review.json"]),
complete_report_retained:true,complete_peer_map_git_blob:c.repair_peer.map_git,complete_peer_map_sha256:c.repair_peer.sha256,
native_acceptance:false,old_source:even.source_sha256,old_failure:"ORIGINAL639_FOUR_OMEGA_GOALS_AT_LINE89",
all_seven_headers_six_other_bodies_two_predicates_four_aliases_two_audits_literal:true,
prior_complete_root414_report_path:even.source_review.path};
const targets=[target,...cl(op.targets.slice(2))],a=P.sourceFacts(old[even.source_file]),b=P.sourceFacts(i.repair);

const audit={
schema:"p196-native640-full-audit-source-rebinding/v1",status:"ALL_235_REMAINING_EXPECTED_FULL_NAMES_LITERAL_SOURCE_ONLY",
inherited_complete_evidence:{file:"audits/COMPLETE_QUALIFICATION_REVIEW.json",...H.id(f["audits/COMPLETE_QUALIFICATION_REVIEW.json"])},
prior639_source_adoption:{file:"audits/native639_source_scope_adoption.json",...H.id(f["audits/native639_source_scope_adoption.json"])},
accepted655_removed_target:{module:opening.module,source_sha256:opening.source_sha256,expected_audits:opening.expected_audits},
source_delta:{old:H.id(old[even.source_file]),current:rid,exact_delta:H.id(f["repairs/even_opening_432406_exact_delta.json"]),
changed_body:"seven_even_head_scalar",imports_unchanged:JSON.stringify(a.imports)===JSON.stringify(b.imports),
options_unchanged:JSON.stringify(a.settings)===JSON.stringify(b.settings),
all_declaration_headers_unchanged:JSON.stringify(a.declarations.map(x=>[x.name,x.kind,x.header]))===JSON.stringify(b.declarations.map(x=>[x.name,x.kind,x.header])),
all_print_selectors_unchanged:JSON.stringify(a.audits)===JSON.stringify(b.audits)},
targets:38,audits:235,removed_accepted_audits:4,changed_remaining_expected_names:0,remaining37_sources_literal:true,
names_by_module:targets.map(t=>({module:t.module,source_sha256:t.source_sha256,expected_audits:t.expected_audits})),
native_verifier_changed:false,
qualification:"Historical239-name printer evidence is literal. Four audits now belong to accepted655 and are not rerun. Remaining235 full names, namespaces and public headers are unchanged."};
f["audits/native640_source_scope_adoption.json"]=j(audit);
const scope={
schema:"p196-native640-root-delegated-fixed-scope/v1",status:"INACTIVE_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",owner:"Root",
accepted_count:655,accepted_input_pairs:321,source_object_bytes:237176409,selected_body_count:643,all_provider_output_bytes:797592987,
targets:38,theorem_bodies:399,audits:235,source_bytes:711572,base_commit:c.control_base_commit,base_tree:c.control_base_tree,
accepted_authority_commit:c.accepted_publication,accepted_authority_tree:c.accepted_tree,
inherited_workflow_count:71,prospective_workflow_count:72,
original639:{run:c.run,job:c.job,attempt:1,candidate:c.head,tree:c.original_tree,artifact_id:c.artifact_id,
artifact_bytes:c.artifact_bytes,artifact_sha256:c.artifact_sha256,accepted_prefix:[655],failed_original_position:2,later_unattempted:37,original_console:"CLOSED"},
original639_terminal_checkpoint:{file:"root_authority/original639_terminal_checkpoint.json",...H.id(i.intake)},
repair:{source:rid,bodies:7,audits:2,interfaces_preserved:true,source_peer_checks:144,report_file:"adopted_peers/even_opening_432406_cap144_review.json"},
fixed_order:"Original639 positions2..39, with only oldposition2 EvenOpening replaced by reviewed432406. Other37 target records and235 full audit names remain literal. Accepted655 OpeningRows is input-only.",
no_accepted_reexecution:true,native_resource_changes:false,newer_source_branches_excluded:true,
retained_late_repeated:cl(JSON.parse(old["root_authority/ROOT_SCOPE.json"]).retained_late_repeated),
provider_directory:i.contract.packet_directory,provider_author_map_git_blob:i.providerMapGit,provider_author_map_sha256:i.providerMapSha,
upload_only_exclusions:["p196_native640_original639_copy321/P196_Original639_52059354202.zip"],
archive_prefix_observed:false,archive_crcs_observed:false,publication_or_activation_by_author:false};
f["root_authority/ROOT_SCOPE.json"]=j(scope);
const plan=cl(op);
plan.schema="p196-native640-ordered-new-target-plan/v1";plan.status="INACTIVE_FIXED38_ROOT_REVIEW_AND_ACTIVATION_REQUIRED";
plan.accepted_catalog_unchanged=655;plan.targets=targets;
plan.authority={
core_sha256:H.id(i.core).sha256,core_git_blob:H.id(i.core).git_blob,core_file_in_packet:"core655.json",
closure_file:"accepted321_closure.json",closure_git_blob:H.id(i.closure).git_blob,closure_sha256:H.id(i.closure).sha256,
closure_original_context:655,current655_tuple_identity_verified:true,accepted_pairs:321,maximum_ordinal:655,
current_native_acceptance_commit:c.accepted_publication,current_native_acceptance_file:"adopted_authority/current_native_acceptance.json",
current_native_acceptance_sha256:H.id(i.intake).sha256,current_assessment_reexecuted:false};
plan.providers=[{
id:"original639",packet_directory:i.contract.packet_directory.split("/").at(-1),commit:null,
script:i.contract.script,script_sha256:i.contract.script_identity.sha256,receipt_file:i.contract.receipt_file,
members_file:i.contract.members_file,members_sha256_field:i.contract.members_sha256_field,
pairs:321,bytes:237176409,runtime_archive:cl(i.contract.runtime_archive),receipt_expected:cl(i.contract.receipt_expected),
zero_counters:cl(i.contract.zero_counters),input_manifest_file:"provider_inputs/original639.json",
input_manifest_sha256:H.id(f["provider_inputs/original639.json"]).sha256,
peer:{status:"CURRENT_PROVIDER_AND_FINAL_CONTROL_FULL_PEER_REQUIRED_BEFORE_ACTIVATION",
complete_author_map_git_blob:i.providerMapGit,complete_author_map_sha256:i.providerMapSha,
prior_full_native639_cap_peer:{path:"adopted_peers/native639_cap2448_review.json",...H.id(i.cap639Review),checks:2448,executed_baseline:true},
current_final_peer_recorded_outside_executable_plan:true},source_identity:cl(i.contract.script_identity)}];
plan.provider_catalog={file:"provider_catalog.json",sha256:H.id(f["provider_catalog.json"]).sha256,
pairs:321,selected_pairs:321,excluded_pairs:0,selected_bytes:237176409,all_provider_output_bytes:797592987,
coverage:{original639:{available:321,selected:321,pair_bytes:237176409,runtime_zip_bytes:560416578}},
selection_rule:"Exactly321 current655 tuples from original639: staged320 plus admitted655; runtime ZIP is separate and never a proof target."};
plan.runtime.transport={kind:"ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP",provider_id:"original639",
archive_relative:i.contract.runtime_archive.relative,transport_artifact_id:c.artifact_id,transport_zip_sha256:c.artifact_sha256,additional_downloads:0};
plan.builder.invocation_count=38;
plan.builder.invocation_scope="Attempt exact38 reviewed pending modules once in import order; stop on any failed or incomplete original. Every accepted module, including655,654 and614, is input-only.";
plan.paths={base_environment:"RUNNER_TEMP",preflight_work_child:"p196_native640_preflight",
provider_work_children:{original639:"p196_native640_original639_copy321"},runtime_work_child:"p196_native640_runtime36_restore",
new_target_work_child:"p196_native640_even_opening_remaining",accepted_staging:"lean",fresh_each:true,separate_provider_roots:true};
plan.activation_branch="ci/ffba-even-opening-repair640-20261223";

plan.result_rules=[
"Copy only642 accepted source/object bodies plus the saved runtime ZIP from original639. All previous original consoles remain closed.",
"Compare the single provider with current655 and stage the exact321-pair import closure. Accepted modules are input-only.",
"Attempt exact38 pending targets with399 bodies and235 fully qualified audits in the inherited order. Only EvenOpening changes from d4e602 to reviewed432406; all37 later source texts and full audit names remain literal, including1c804. Stop on first failed or incomplete original.",
"Keep full original results, receipts, source/object snapshots and partial evidence; no retry, automatic acceptance or catalog append.",
"Rehash321 accepted inputs,38 sources, tools and all same-run verified predecessors before/after targets; bind the provider receipt and every copied byte.",
"Project full original result/receipt identities, plan/core/closure/catalog hashes, tools, post-binding flags and original_result.json SHA.",
"Exclude only the exact new enclosing original639 ZIP path from upload; preserve every copied proof file, runtime ZIP, receipt, control and partial original evidence.",
"No newer middle/t9/t16/prefix source, accepted replay or global P196 conclusion is added."];
plan.reuse_history={previous_native639_reuse_history:cl(op.reuse_history),
executed_native639_predecessor:c.head,executed_native639_tree:c.original_tree,
native639_author_map_git_blob:"98e70a640d4a71b7e126c537677f909fe6760899",native639_plan_sha256:H.id(old["target_plan.json"]).sha256,
native639_completed_targets:1,native639_original_console:"CLOSED_NO_REACQUISITION",native639_full_cap2448_peer_adopted:true,
accepted655_reused_without_replay:true,accepted614_already_in_original639_staging:true,
current_first_source_full_cap144_delta_peer:true,current_other37_target_records_literal:true,all_native_resources_literal:true};
plan.scope_revision={old_targets:39,old_theorem_bodies:423,old_audits:239,old_inputs:320,
new_targets:38,new_theorem_bodies:399,new_audits:235,new_inputs:321,old_source_bytes:727539,new_source_bytes:711572,
proposed_parent:c.control_base_commit,root_scope_file:"root_authority/ROOT_SCOPE.json",
root_scope_sha256:H.id(f["root_authority/ROOT_SCOPE.json"]).sha256,outside_fixed38_math_excluded:true};
plan.upload_only_exclusions=cl(scope.upload_only_exclusions);
plan.audit_name_authority=cl(op.audit_name_authority);
plan.audit_name_authority.current_source_adoption_file="audits/native640_source_scope_adoption.json";
plan.audit_name_authority.current_source_adoption_sha256=H.id(f["audits/native640_source_scope_adoption.json"]).sha256;
plan.audit_name_authority.current_source_revision_expected_name_changes=0;
plan.audit_name_authority.current_remaining_public_constants=235;
plan.audit_name_authority.accepted655_audits_removed_without_replay=4;
plan.predecessor_control_authority={
cap:{file:"adopted_peers/native639_cap2448_review.json",...H.id(i.cap639Review),checks:2448},
original_failure:{file:"history/original639_failure_metadata.json",...H.id(f["history/original639_failure_metadata.json"])},
original_terminal_checkpoint:{file:"root_authority/original639_terminal_checkpoint.json",...H.id(i.intake)}};
plan.base_authority={commit:c.control_base_commit,tree:c.control_base_tree,inherited_workflow_count:71,
inventory_file:"inherited_workflow_inventory.json",inventory_sha256:H.id(f["inherited_workflow_inventory.json"]).sha256,
accepted_authority_commit:c.accepted_publication,candidate_owner:"Root"};
f["target_plan.json"]=j(plan);
const selection={schema:"p196-native640-thirtyeight-source-selection/v1",status:"FULL_SOURCE_PEERS_ADOPTED_NATIVE_PENDING",
accepted_count:655,target_count:38,theorem_bodies:399,audits:235,source_bytes:711572,targets:cl(targets),no_accepted_target:true,
only_source_revision:"Drop admittedOpeningRows655 from new targets; replace only failedEvenOpening by432406. Other37 source texts and records are literal.",
audit_names:"Exact235 remaining full public constant names; four accepted655 audits are never replayed."};
f["source_selection.json"]=j(selection);
f["adopted_plan/current_scope_adoption.json"]=j({
schema:"p196-native640-source-and-control-peer-adoption/v1",accepted_count:655,exact_closure_pairs:321,source_count:38,bodies:399,audits:235,
current_changed_source:target.source_review,unchanged_other37_full_source_reports_preserved:true,
previous_complete_control_peer:{file:"adopted_peers/native639_cap2448_review.json",...H.id(i.cap639Review),checks:2448},
original639_completed_targets:1,original639_failure_not_replayed:true,accepted655_reused_without_replay:true,
all_remaining_full_audit_names_literal:true,resources_literal:true,
provider_separate_author_packet:{git_blob:i.providerMapGit,sha256:i.providerMapSha},
whole_current_control_peer:"Separate final complete640 peer required before Root activation."});
return {files:f,plan,scope,audit,source_selection:selection};
})