function buildRequired10Caller(base,input,config,env){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const c=clone(base),m=input.metadata;
 c.branch=config.branch;c.parent_commit=config.parent;c.verified_dependency_count=439;
 c.restoration_helper=clone(input.programs.wrapper.current.pin);
 c.publication_helper=clone(input.programs.publication_helper.current.pin);
 c.last_source_delta=clone(input.programs.gate.delta_pin);
 c.controller_sha256=input.programs.gate.current.pin.sha256;
 c.target_order=clone(m.TARGET_SPEC.current.body.source_order);
 c.targets=clone(m.TARGET_SPEC.current.body.targets);
 c.target_reachable_project_dependencies=clone(m.IMPORT_CLOSURE.current.body.accepted_project_dependencies);
 c.target_reachable_project_dependency_count=244;
 c.scope="Exactly10 original36-required unfinished targets and12 endpoint audits. Restore439 accepted modules copy-only; preserve all original16/21 records and5 unrelated source drafts.";
 c.accepted_context=clone(config.selected_context);
 c.base438_context=clone(config.base438_context);
 for(const [name,entry]of Object.entries(env.admitted_entries)){
  if(Object.prototype.hasOwnProperty.call(c.modules,name))throw Error("accepted singleton collision");
  c.modules[name]=clone(entry);
 }
 c.files=clone(m.STAGED_FILES.current.body.files);
 c.accepted_after322_groups.push(clone(input.new_copy_group.body));
 c.original_fresh16_inputs_api=clone(input.new_copy_group.body.original_publication_helper);
 c.original_fresh16_caller_envelope=clone(input.new_copy_group.body.original_caller_envelope);
 c.selected_hosted_dual_copy=clone(env.dual);c.selected_hosted_adjacent_copy=clone(env.adjacent);
 c.query22_original36_required10_thirteen_zero_early_source02_preparation=clone(env.preparation);
 for(const row of env.new_public_rows){
  if(!row.path||!row.blob||!row.sha256||!Number.isInteger(row.bytes))throw Error("incomplete new public row");
  const pin={sha256:row.sha256,bytes:row.bytes};
  if(Object.prototype.hasOwnProperty.call(c.public_files,row.path)){
   if(JSON.stringify(c.public_files[row.path])!==JSON.stringify(pin))throw Error("public alias collision: "+row.path);
  }else c.public_files[row.path]=pin;
 }
 return c;
}