function preparePersistentRepairInputs(D,I,T,H){
  const clone=x=>JSON.parse(JSON.stringify(x));
  const C={
    schema:"p196.persistent_prefix.repair1.operations_task.v1",
    module:"P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001",
    namespace:"Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001",
    source_commit:"9fb79650837a978effc294a56321beadc2f21dc4",
    source_prefix:"reproduction/actual196_candidate110_split21_41ada/persistent_prefix_register_0001/elaboration_repair_0001/source_preparation",
    source:clone(I.source.pin),
    independent_API_commit:"3a219c57a1b28d7edab9878ba95eaf4e1601aed3",
    independent_API_record:clone(I.independent_API.pin),
    independent_API_readback:"836f57932f0ea00ecfb8ab6191953fc07d12b387",
    Root_API_commit:"d5b08bcb06f2521ba1c185489dce87356c70bd75",
    Root_API_record:clone(I.Root_API.pin),
    Root_API_path:"reproduction/actual196_candidate110_split21_41ada/persistent_prefix_register_0001/elaboration_repair_0001/reviews/Root_source_API/Root_source_API_review.json",
    donor_commit:"d77ca44097234dfe5f0c63f4502eccec1fdccac4",
    donor_Root_operations:"23c0327ad2d265fa71024961ce82d6e656a5f8ab",
    donor_package:"reproduction/actual196_candidate110_split21_41ada/persistent_prefix_register_0001/hosted_first_compile",
    package:"reproduction/actual196_candidate110_split21_41ada/persistent_prefix_register_0001/elaboration_repair_0001/hosted_first_compile",
    runtime_relative:"persistent_prefix_register_0001/elaboration_repair1_compile",
    staging:"/tmp/p196_persistent_prefix_register_0001_elaboration_repair1_compile_staging",
    branch:"research/41ada-persistent-prefix-register-0001-elaboration-repair1-compile",
    workflow:".github/workflows/research-41ada-persistent-prefix-register-0001-elaboration-repair1-compile.yml",
    failure_commit:"1b721c0f29b053bba6a37c3e637ced9931c6c310",
    failure_record:clone(I.failure_verification.pin),
    old_actual:clone(I.source_request.value.failed_actual),
    original_and_decoder_closed:{original:1,decoder:1,archive:0},
    endpoints:clone(I.Root_API.value.ordered_endpoints),
    accepted_dependencies:13,target_closure:14,source_directory_files:8,
    declaration_headers:23,definitions:10,material_source_edits:2,
    limits:clone(I.Root_API.value.resource_proposal),
    actual:{source_commit:null,run_id:null,job_id:null,object:null,compile_receipt:null,kernel_receipt:null,axiom_receipt:null},
    source_status:"UNCOMPILED",subject_calls:0,old_validator_replays:0,activation_calls:0,ref_mutations:0
  };
  const rawByGit=new Map(Object.values(D).filter(x=>typeof x.raw==="string").map(x=>[x.pin.git_blob,x]));
  for(const x of Object.values(I))if(x&&typeof x.raw==="string")rawByGit.set(x.pin.git_blob,x);
  const rows=T.top.filter(x=>x.type==="file").map(x=>({path:x.name,git_blob:x.sha,bytes:x.size,mode:"100644"}))
    .concat(T.inputs.tree.filter(x=>x.type==="blob").map(x=>({path:"inputs/"+x.path,git_blob:x.sha,bytes:x.size,mode:x.mode})));
  const sourceFiles={};
  for(const row of rows){const b=rawByGit.get(row.git_blob);if(!b||b.pin.bytes!==row.bytes)throw Error("Missing exact source body "+row.path);sourceFiles[row.path]={raw:b.raw,pin:clone(b.pin),known_existing:true};}
  if(rows.length!==8||T.inputs.truncated)throw Error("Current source directory scope");
  const old=JSON.parse(D["reference/accepted_source_inventory.json"].raw), inv=clone(old);
  Object.assign(inv,{source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_review_commit:C.independent_API_commit,Root_source_API_commit:C.Root_API_commit,
    historical_original_source_inventory:clone(D["reference/accepted_source_inventory.json"].pin),
    target_source_commit:C.source_commit,material_source_edits:2,actual_declaration_count:23,all_23_declaration_headers_unchanged:true,
    prior_target_failure:{commit:C.failure_commit,record:C.failure_record,actual:C.old_actual,closed:C.original_and_decoder_closed},
    scope:"The same thirteen accepted source/object rows are retained unchanged. Only the current target and its source/API binding are replaced by the material two-site repair."});
  const inventoryRaw=JSON.stringify(inv,null,2)+"\n";
  return {config:C,sourceFiles,source_inventory:{raw:inventoryRaw,pin:H.pinText(inventoryRaw),value:inv},source_directory_rows:rows,accepted_pairs_changed:false};
}