function buildRemaining28Caller(){
 const C=load("r29z:CALLER"),R=load("r29z:RUNTIME"),cfg=load("r28:CONFIG"),clone=x=>JSON.parse(JSON.stringify(x)),c=clone(C),P=load("r28:INPUT_PROGRAMS"),group=load("r29z:COPY_GROUP"),selected=load("r28:SELECTED426");
 c.branch=cfg.branch;c.parent_commit=cfg.parent;c.verified_dependency_count=426;c.restoration_helper=P.wrapper.current.pin;c.publication_helper=P.publication_helper.current.pin;c.controller_sha256=P.gate.current.pin.sha256;
 c.target_order=load("r28:ORDER");c.targets=clone(load("r28:TARGETS"));c.target_reachable_project_dependencies=clone(load("r28:IMPORT_PROJECTION").accepted_project_dependencies);c.target_reachable_project_dependency_count=239;c.scope=load("r28:SCOPE");
 c.base425_context=clone(C.accepted_context);c.accepted_context=load("r28:SELECTED426_pin");c.modules=clone(selected.modules);c.files=clone(load("r28:STAGED_MAP"));
 c.accepted_after322_groups=[...clone(C.accepted_after322_groups),clone(group)];
 c.original_remaining29_inputs_api=clone(group.original_publication_helper);c.original_remaining29_caller_envelope=clone(group.original_caller_envelope);
 c.selected_hosted_dual_copy=clone(load("r28:SELECTED_DUAL"));c.selected_hosted_adjacent_copy=clone(load("r28:SELECTED_ADJACENT"));
 c.query22_reviewed_remaining28_generic_seventeen_obstruction_source02_preparation={
  schema:"p196.reviewed-remaining28-obstruction-source02-preparation.v1",status:"FROZEN28_TARGETS41_AUDITS_FIRST_SOURCE02_ROOT_ACTIVATION_PENDING",
  baseline_runtime:load("r29z:RUNTIME_identity"),baseline_caller:R.caller,baseline_candidate:"cc37ac37a5d5bb5018bb927fdedf3a1ef7c0818a",original_receipt:cfg.parent,
  plan:load("r28:NATIVE_PLAN_pin"),plan_delta:load("r28:NATIVE_PLAN_DELTA_pin"),copy_plan:load("r28:COPY_PLAN_pin"),copy_plan_delta:load("r28:COPY_PLAN_DELTA_pin"),
  source_records:load("r28:SOURCE_RECORDS_pin"),source_inventory:load("r28:SOURCE_INVENTORY_pin"),source_recipe:load("r28:SOURCE_RECIPE_pin"),target_spec:load("r28:TARGET_SPEC_pin"),import_closure:load("r28:IMPORT_CLOSURE_pin"),staged_file_map:load("r28:STAGED_FILES_pin"),counts:load("r28:COUNTS"),
  controls:Object.fromEntries(Object.entries(P).map(([k,v])=>[k,v.current.pin])),program_deltas:Object.fromEntries(Object.entries(P).map(([k,v])=>[k,v.delta.pin])),program_input:load("r28:PROGRAM_INPUT_pin"),author_program_checks:load("r28:PROGRAM_CHECKS_pin"),independent_program_peer:load("r28:PROGRAM_PEER_pin"),independent_program_handoff:load("r28:PROGRAM_PEER_HANDOFF_pin"),baseline_runtime_binding:load("r28:BASELINE_RUNTIME_BINDING_pin"),
  source_changes:1,audit_changes:0,source_repair:load("r28:NATIVE_PLAN").source_repair,selected_context:load("r28:SELECTED426_pin"),canonical_registry:load("r28:CANONICAL423_pin"),root_context_admission:load("r28:ROOT_ADMISSION_pin"),closed_previous_attempt:load("r28:CLOSED_PREVIOUS29_pin"),
  original_remaining29_inputs_dispatch:load("r28:HISTORICAL29_DISPATCH_pin"),guard_label_only:cfg.guard,copy_operation_id:cfg.copy_operation_id,adjacent_copy_operation_id:cfg.adjacent_copy_operation_id,checkout:load("r28:CHECKOUT_CONTRACT"),caller_builder:load("r28:CALLER_BUILDER_pin"),
  operations:{original:0,helper:0,decoder:0,compiler:0,replay:0,audit:0,ref:0},
  qualification:"Preserve every old caller field, accepted record and public-file value except the explicit active identity/target/map/copy-plan joins in the complete derivative. The remaining28 are old indices1..28 with only the reviewed first source changed; accepted GenericSeventeenZeroExcluded is copy-only."
 };
 for(const row of load("r28:PUBLIC_PREPLAN_ROWS")){
  const prev=c.public_files[row.path];if(prev&&(prev.sha256!==row.sha256||prev.bytes!==row.bytes))throw Error("Public-file replacement "+row.path);
  if(!prev)c.public_files[row.path]={sha256:row.sha256,bytes:row.bytes};
 }
 if(c.status!=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"||Object.keys(c.files).length!==1060||Object.keys(c.modules).length!==426||c.target_order.length!==28||c.accepted_after322_groups.length!==39)throw Error("Caller active contract");
 for(const [k,v]of Object.entries(C.modules))if(JSON.stringify(c.modules[k])!==JSON.stringify(v))throw Error("Old module changed "+k);
 for(const [k,v]of Object.entries(C.public_files))if(JSON.stringify(c.public_files[k])!==JSON.stringify(v))throw Error("Old public row changed "+k);
 const raw=JSON.stringify(c,null,2)+"\n";store("r28:CALLER",c);store("r28:CALLER_TEXT",raw);
 return c;
}