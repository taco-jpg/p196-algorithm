function buildFresh29Caller(){
 const clone=x=>JSON.parse(JSON.stringify(x)),old=load("remaining29:CALLER"),cfg=load("r29z:CONFIG"),ps=load("r29z:PROGRAMS"),c=clone(old),p=load("r29z:NATIVE_PLAN");
 c.parent_commit=cfg.parent;c.branch=cfg.branch;c.controller_sha256=ps.gate.current.pin.sha256;c.restoration_helper=ps.wrapper.current.pin;c.publication_helper=ps.publication_helper.current.pin;
 c.targets=clone(load("r29z:TARGETS"));c.files=clone(load("r29z:STAGED_MAP"));c.scope=p.scope;
 c.selected_hosted_dual_copy=clone(load("r29z:DUAL_PLAN_SELECTION"));c.selected_hosted_adjacent_copy=clone(load("r29z:ADJACENT_PLAN_SELECTION"));
 c.query22_reviewed_remaining29_generic_seventeen_zero_source02_preparation={
  schema:"p196.reviewed-remaining29-generic17zero-source02-preparation.v1",status:"FROZEN29_TARGETS44_AUDITS_FIRST_SOURCE02_ROOT_ACTIVATION_PENDING",
  baseline_runtime:load("remaining29:RUNTIME_pin"),baseline_caller:load("remaining29:CALLER_pin"),baseline_candidate:"ef65046bb5b663c1c8c82abd6918db3012666e9b",failed_receipt:cfg.parent,
  plan:load("r29z:NATIVE_PLAN_pin"),plan_delta:load("r29z:DELTA:PLAN_pin"),copy_plan:load("r29z:COPY_PLAN_pin"),copy_plan_delta:load("r29z:DELTA:COPY_PLAN_pin"),
  source_records:load("r29z:SOURCE_RECORDS_pin"),source_inventory:load("r29z:SOURCE_INVENTORY_pin"),source_recipe:load("r29z:SOURCE_RECIPE_pin"),target_spec:load("r29z:TARGET_SPEC_pin"),import_closure:load("r29z:IMPORT_CLOSURE_pin"),staged_file_map:load("r29z:STAGED_FILES_pin"),
  counts:clone(p.counts),controls:Object.fromEntries(Object.entries(ps).map(([k,v])=>[k,v.current.pin])),program_deltas:Object.fromEntries(Object.entries(ps).map(([k,v])=>[k,v.delta.pin])),
  program_input:load("r29z:CURRENT_PROGRAM_INPUT_pin"),author_program_correction:load("r29z:PROGRAM_CORRECTION02_pin"),independent_program_peer:load("r29z:PROGRAM_PEER_pin"),
  source_changes:1,audit_changes:0,source_repair:clone(p.source_repair),selected_context:clone(old.accepted_context),canonical_registry:clone(load("remaining29:RUNTIME").canonical_actual_context),root_context_admission:clone(load("remaining29:RUNTIME").root_admission),
  closed_previous_attempt:load("r29z:CLOSED_PREVIOUS29_pin"),root_zero_credit_adoption:load("r29z:ZERO_ADOPTION_pin"),guard_label_only:cfg.guard,copy_operation_id:cfg.copy_operation_id,adjacent_copy_operation_id:cfg.adjacent_copy_operation_id,
  checkout:clone(p.checkout),caller_builder:load("r29z:CALLER_BUILDER_pin"),operations:{original:0,helper:0,decoder:0,compiler:0,replay:0,audit:0,ref:0}
 };
 for(const pin of load("r29z:PUBLIC_ROWS_BEFORE_CALLER")){if(c.public_files[pin.path]&&(c.public_files[pin.path].sha256!==pin.sha256||c.public_files[pin.path].bytes!==pin.bytes))throw Error("Old public row changed "+pin.path);c.public_files[pin.path]={sha256:pin.sha256,bytes:pin.bytes};}
 const text=JSON.stringify(c,null,2)+"\n",hash=eval("("+load("p196_hash_utf8_function")+")"),git=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")");
 const pin={blob:git(text),...hash(text),path:cfg.package+"/source_pins_chain.json"};
 if(pin.bytes>33554432||Object.keys(c.files).length!==1059||Object.keys(c.modules).length!==425||c.target_order.length!==29||c.status!=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT")throw Error("Caller cap/shape/status");
 return{caller:c,text,pin};
}