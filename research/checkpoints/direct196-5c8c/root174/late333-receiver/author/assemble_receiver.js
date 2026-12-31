
const J=x=>JSON.stringify(x,null,2)+"\n",D=I.donor;
const target=JSON.parse(I.targets)[0],config=JSON.parse(I.config);
const pp=H.pin(I.plan),rp=H.pin(I.runner),sp=H.pin(I.source_peer_report),smp=H.pin(I.source_peer_map);
const donorContext=JSON.parse(D.context);
const context={
 schema:"p196.late333.core26.executable-context-contract.v1",
 status:"COMPLETE_PROGRAMS_UNACTIVATED_PYTHON_NOT_RUN",
 selection:JSON.parse(I.plan).targets,
 counts:{providers:26,targets:1,nodes:27,project_edges:42,pending:0,theorems:1,predicates:0,axiom_outputs:1},
 selected_plan:pp,
 source_peer:{packet:smp,report:sp,independent:true,kernel_execution_claimed:false},
 join:H.pin(I.join),
 programs:{runner:rp,prepare:H.pin(I.prepare),tests:H.pin(I.tests),config:H.pin(I.config),closed:H.pin(I.closed),targets:H.pin(I.targets),delta:{relative_path:"EXACT_CONTROL_DELTA.json"}},
 reuse:{a0_receiver_packet:H.pin(D.packet),a0_runner:H.pin(D.runner),distinct_a0_controller_peer:H.pin(D.control_peer),distinct_a0_controller_report:H.pin(D.control_peer_report),a0_source_status:"UNCHANGED_SEPARATE_SELECTION",carrier_commit:"d8aa739bc89d3623152fb03df8ecd041d0022760",carrier_descriptors_scope:"90 retained references only; no selected route uses them",original_artifact_metadata:H.pin(D.artifact_metadata),actual_current_artifact_acquisition:false},
 resources:{selected:config.limits,runner_budget_seconds:750,native59_historical:donorContext.resources.native59_historical,policies_merged:false},
 runtime:donorContext.runtime,
 transport:{selected_provider_count:26,source_bytes:461166,object_bytes:26342944,archive_count:1,original_archive:JSON.parse(I.closed).archives.original334_actions,selected_member_count:52,unused_selected_graph_nodes:0,unused_provider_fetches:0,reference_metadata_not_executed:true},
 entry_conditions:[
 "Materialize the exact manifest files at the proposed packet prefix.",
 "Run the unchanged pure-preparation mechanism and all9 mandatory actual Python regressions; NOT_RUN here.",
 "Obtain a fresh exclusive owner task, lease/fence and current source-consumption check; no current task is invented.",
 "Obtain a genuine distinct PASS_LATE333_CORE26_RECEIVER_CONTROL_REVIEW report binding this runner SHA, source bef9e986, provider_count26 and failed0.",
 "Bind actual preparation commit, source/control peer and workflow/bootstrap in a separately reviewed activation; supplied config remains enabled=false/task=null.",
 "Use only the existing reviewed main/push/attempt1 ownership route. No workflow or ref is authored here.",
 "Emit a fresh native BOOTSTRAP.json at actual job start; PREPARATION_BOOTSTRAP.json cannot supply that origin."
 ],
 gates:["compile","default_replay","imported_axiom_audit","full_literal_audit"],
 provider_execution_permitted:false,canonical_pool_mutation:false,complete_original_logs_required:true,
 operations:{Python:0,raw_provider_acquisition:0,archive_acquisition:0,native:0,reservation:0,workflow_change:0,ref_change:0},
 next_review:"Review the exact recorded a0-to-late333 code/data inverse, actual source-peer binding and reduced graph; no accepted-provider proof rerun."
};
const delta={schema:"p196.late333.core26.exact-receiver-delta.v1",status:"SOURCE_CONTROL_ONLY_UNACTIVATED",donor_packet:H.pin(D.packet),donor_distinct_control_peer:H.pin(D.control_peer),code_edits:[
{donor_key:"runner",selected_path:"HOSTED_RUNNER.py",original:H.pin(D.runner),selected:H.pin(I.runner),edits:I.runner_edits},
{donor_key:"prepare",selected_path:"prepare_receiver.py",original:H.pin(D.prepare),selected:H.pin(I.prepare),edits:I.prepare_edits},
{donor_key:"tests",selected_path:"test_receiver_context.py",original:H.pin(D.tests),selected:H.pin(I.tests),edits:I.tests_edits}
],data_changes:[],preserved_scope:{native_gate_block:"literal",resources:"literal",accepted_source_and_object_decoders:"literal",original_artifact_archive:"literal",all26_original_records:"whole-literal",pending_provider_count:0},qualification:"Apply each recorded replacement forward in order, or backwards in reverse order, requiring its exact occurrence count. Data before/after bodies are complete. Original a0 context stays frozen; these are different selected module paths. Generated manifest binds all resulting bodies. No Python/native test or acceptance is inferred."};
for(const [donorKey,path,body]of[["config","CONFIG.unactivated.json",I.config],["closed","CLOSED_ACCEPTED_OBJECT_MANIFEST.json",I.closed],["targets","TARGETS.json",I.targets],["context","EXECUTABLE_CONTEXT.json",J(context)],["readme","README.md",I.readme]])delta.data_changes.push({donor_key:donorKey,selected_path:path,original:H.pin(D[donorKey]),selected:H.pin(body),before:D[donorKey],after:body});
const C={
 "HOSTED_RUNNER.py":I.runner,"prepare_receiver.py":I.prepare,"test_receiver_context.py":I.tests,
 "CONFIG.unactivated.json":I.config,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":I.closed,
 "TARGETS.json":I.targets,"STANDARD_LIBRARY_PINS.json":D.stdlib,
 "CURRENT_SOURCE_REVIEW.json":I.source_peer_report,"source_peer/PACKET.json":I.source_peer_map,
 "EXACT_CONTROL_DELTA.json":J(delta),"EXECUTABLE_CONTEXT.json":J(context),"README.md":I.readme,
 "SELECTED26_DEPENDENCY_PLAN.json":I.plan,"ACCEPTED1038.json":D.registry,"CONSUMED710.json":D.ledger,
 "JOIN_ACCEPTED1038.json":I.join,"CORE_CONTRACT.json":I.contract,
 [target.source_archive_path]:I.source,[target.audit_archive_path]:I.full,[target.imported_axiom_archive_path]:I.imported
};
const manifest={schema:"p196.late333.core26.unactivated-packet-manifest.v1",status:"UNACTIVATED_SOURCE_ONLY_PYTHON_TESTS_REQUIRED",repository:"taco-jpg/p196-algorithm",suggested_repository_prefix:"research/checkpoints/direct196-5c8c/late333-core26-receiver",provider_count:26,target_count:1,node_count:27,project_edges:42,source_git_blob:target.source_git_sha1,files:Object.entries(C).map(([name,body])=>({name,mode:"100644",pin:H.pin(body)})),references_only:{a0_receiver_packet:H.pin(D.packet),a0_receiver_distinct_peer:H.pin(D.control_peer),carrier_commit:"d8aa739bc89d3623152fb03df8ecd041d0022760",carrier_subtree:"1c3ca192537be4b3f09be997782da3faa81d878d",retained_ancillary_carrier_descriptors:90,selected_ancillary_carrier_fetches:0,actual_pairs_to_restore:26,raw_binaries_included:false},tests:{regressions:9,status:"NOT_RUN",mandatory_before_native:true},activation:false,native_actions:0};
C["MANIFEST.json"]=J(manifest);
return {context:J(context),delta:J(delta),manifest:J(manifest),candidate:C};
