function buildHalfCycleSource03Caller(){
 const cp=x=>JSON.parse(JSON.stringify(x)),I=load("hc3:PROGRAM_INPUT"),cfg=I.config,d=load("hc3:CONCRETE_METADATA_DRAFT"),P=load("hc3:NATIVE_PLAN"),base=load("hc3:BASE_CALLER"),c=cp(base),newPins=load("hc3:NEW_PUBLIC_PINS");
 c.branch=cfg.branch;c.parent_commit=cfg.parent;c.restoration_helper=cp(I.program_pins.wrapper);c.publication_helper=cp(I.program_pins.publication_helper);c.controller_sha256=I.program_pins.gate.sha256;c.accepted_context=cp(cfg.selected_context);
 c.target_order=cp(I.metadata.current.TARGET_SPEC.source_order);c.targets=cp(I.metadata.current.TARGET_SPEC.targets);c.files=cp(I.metadata.current.STAGED_FILES.files);c.scope=d.scope;
 c.selected_hosted_dual_copy=cp(P.selected_hosted_dual_copy);c.selected_hosted_adjacent_copy=cp(P.selected_hosted_adjacent_copy);
 for(const pin of newPins){if(!pin.path||!pin.blob||!pin.sha256||!Number.isInteger(pin.bytes))throw Error("Invalid new public pin");if(Object.prototype.hasOwnProperty.call(c.public_files,pin.path))throw Error("New public path collides with baseline");c.public_files[pin.path]={sha256:pin.sha256,bytes:pin.bytes};}
 c.query22_second_placement_half_cycle_source03_pilot_preparation={
  schema:"p196.halfcycle-source03-caller-preparation.v1",status:"PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT",
  baseline_runtime:load("hc1:RUNTIME_pin"),baseline_caller:load("hc3:BASE_CALLER_pin"),baseline_candidate:"5dffe4574ffcb68bb8d895f77957c26739b7f6a0",original_receipt:cfg.parent,
  plan:load("hc3:NATIVE_PLAN_pin"),plan_delta:load("hc3:NATIVE_PLAN_DELTA_pin"),copy_plan:load("hc3:COPY_PLAN_pin"),copy_plan_delta:load("hc3:COPY_PLAN_DELTA_pin"),
  source_records:I.metadata.pins.SOURCE_RECORDS,source_inventory:I.metadata.pins.INVENTORY,source_recipe:load("hc3:SOURCE_RECIPE_pin"),target_spec:I.metadata.pins.TARGET_SPEC,import_closure:I.metadata.pins.IMPORT_CLOSURE,staged_file_map:I.metadata.pins.STAGED_FILES,
  counts:cp(d.counts),operative_counts:load("hc3:OPERATIVE_COUNTS_pin"),controls:cp(I.program_pins),program_deltas:cp(I.delta_pins),program_input:load("hc3:PROGRAM_INPUT_pin"),author_program_checks:I.author_checks,program_handoff:{...load("hc3:PROGRAM_HANDOFF_pin"),path:cfg.package+"/PROGRAM_HANDOFF.json"},independent_program_peer:d.peer,independent_program_handoff:d.peerHandoff,source_peer:cfg.source_peer,
  new_sources:1,endpoint_audits:1,selected_context:cfg.selected_context,canonical_registry:cfg.canonical_context,root_context_admission:cfg.root_admission,closed_predecessor:load("hc3:CLOSED_SOURCE02_pin"),new_copy_groups:0,source_scope:d.scope,
  guard_label_only:cfg.guard,copy_operation_id:cfg.copy_operation_id,adjacent_copy_operation_id:cfg.adjacent_copy_operation_id,checkout:cp(P.checkout),limits:cp(P.limits),guard_created:false,ref_created:false,activation_owner:"/root",strict_readers_unchanged:true,all_accepted438_records_literal:true,all41_groups_literal:true,
  inherited_current_accepted_import_closure:{role:"ARCHIVAL_UNCONSUMED_BASELINE_LIST",entries:base.current_accepted_import_closure.length,operative_field:"target_reachable_project_dependencies",operative_entries:143,baseline_bytes_literal:true},
  inherited_last_source_delta:{role:"ARCHIVAL_UNCONSUMED_BASELINE_PIN",pin:cp(base.last_source_delta),current_gate_delta:I.delta_pins.gate},
  no_minimal2_or_fresh16_outcome_dependency:true,global_later_admissions_not_replaced:true,
  saved_caller_recovery:load("hc3:BASE_CALLER_RECOVERY_pin")||load("hc3:BASE_RECOVERY_pin"),
  saved_baseline_parts:{blob:"59d27719b935261b7e2d28c2d65d7fc8636b53e3",sha256:"5e9aabde86c41313c8b56880becf35601206c52dbb3b1244f6776939de1c6beb",bytes:6047},
  current_caller_provider_requests:0,range_requests:0,original_requests:0
 };
 return c;
}
