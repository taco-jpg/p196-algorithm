function prepareGitIdentifierWidthCorrection(parentFiles,hash,finding,inspectionIncident){
 const files={...parentFiles},history="history/git_identifier_width_correction_0001";
 const setRaw=(path,raw)=>files[path]={raw,pin:hash(raw)};
 const setJSON=(path,value)=>setRaw(path,JSON.stringify(value,null,2)+"\n");
 const beforePaths=["restore_inputs.py","run_first_official.py","plan.json","derivations/restore_inputs.py.json","derivations/run_first_official.py.json","source_method.json","metadata/current_dispatch_bindings.json","activation_dispatch_contract.json","validation/comparison_summary.json","review_request.json","source_manifest.json","owned_decoder/review_request.json","README.md"];
 for(const p of beforePaths)files[history+"/before/"+p]=parentFiles[p];
 files[history+"/finding.json"]={raw:finding.raw,pin:finding.pin};
 setJSON(history+"/metadata_inspection_incident.json",inspectionIncident);
 const operations=[];
 function edit(path,before,after,count){
  const current=files[path].raw,positions=[];let at=current.indexOf(before);
  while(at>=0){positions.push(at);at=current.indexOf(before,at+before.length);}
  if(positions.length!==count)throw Error(path+": exact occurrence count "+positions.length+" != "+count);
  const updated=current.split(before).join(after),record={before,after,count,positions,before_sha256:files[path].pin.sha256,after_sha256:hash(updated).sha256};
  setRaw(path,updated);operations.push({path,...record});return record;
 }
 const restorerEdit=edit("restore_inputs.py","[0-9a-f]{87}","[0-9a-f]{40}",3);
 const plan=JSON.parse(parentFiles["plan.json"].raw);
 if(plan.restorer_sha256!==parentFiles["restore_inputs.py"].pin.sha256)throw Error("Old restorer plan binding");
 plan.restorer_sha256=files["restore_inputs.py"].pin.sha256;
 setJSON("plan.json",plan);
 const coordinatorWidthEdit=edit("run_first_official.py","[0-9a-f]{87}","[0-9a-f]{40}",2);
 const coordinatorPlanEdit=edit("run_first_official.py",parentFiles["plan.json"].pin.sha256,files["plan.json"].pin.sha256,1);
 for(const[path,edits]of [["restore_inputs.py",[restorerEdit]],["run_first_official.py",[coordinatorWidthEdit,coordinatorPlanEdit]]]){
  const dp="derivations/"+path+".json",d=JSON.parse(parentFiles[dp].raw);
  if(d.current.sha256!==parentFiles[path].pin.sha256)throw Error("Old derivative current pin");
  d.current=files[path].pin;d.edits.push(...edits);d.operations+=edits.length;d.substitutions+=edits.reduce((n,x)=>n+x.count,0);
  setJSON(dp,d);
 }
 const method=JSON.parse(parentFiles["source_method.json"].raw);
 for(const path of ["restore_inputs.py","run_first_official.py"]){
  const d=JSON.parse(files["derivations/"+path+".json"].raw);
  method.derivatives[path].current=files[path].pin;method.derivatives[path].operations=d.operations;method.derivatives[path].substitutions=d.substitutions;
 }
 method.preexecution_correction={parent_commit:"9a48ab5f4c1e842eb7b0bc8c53e9d8704a3c1591",finding:history+"/finding.json",git_identifier_width:40,accepted_dependencies:87,changed_program_paths:["restore_inputs.py","run_first_official.py"],width_substitutions:5,dependent_plan_pin_substitutions:1,original_source_not_executed:true,old_checks_replayed:0};
 setJSON("source_method.json",method);
 const changedDigests={plan_sha256:files["plan.json"].pin.sha256,coordinator_sha256:files["run_first_official.py"].pin.sha256,restorer_sha256:files["restore_inputs.py"].pin.sha256};
 const dispatch=JSON.parse(parentFiles["metadata/current_dispatch_bindings.json"].raw);
 for(const field of dispatch.fields)if(Object.hasOwn(changedDigests,field.field))field.value=changedDigests[field.field];
 setJSON("metadata/current_dispatch_bindings.json",dispatch);
 const activation=JSON.parse(parentFiles["activation_dispatch_contract.json"].raw);
 Object.assign(activation.current_digest_values,changedDigests);setJSON("activation_dispatch_contract.json",activation);
 setRaw("README.md",parentFiles["README.md"].raw+"\n## Git identifier width correction\n\nRoot found five Git-identifier guards incorrectly changed from width 40 to the dependency count 87. This unactivated predecessor is preserved. The current correction changes those five widths back to 40 and updates only dependent source/control descriptors. Accepted dependency count 87, all mathematical bytes, the saved object, all restoration/protection maps, the decoder and resource limits remain unchanged. Prior 10,431 passed author comparisons remain historical; they did not detect this defect and are not a substitute for the current independent source review. No old comparisons or subject programs were replayed.\n");
 const correction={
  schema:"p196-factored6-official-git-width-exact-correction-v1",
  status:"SOURCE_ONLY_CORRECTION_PENDING_CURRENT_INDEPENDENT_REVIEW",
  parent_commit:"9a48ab5f4c1e842eb7b0bc8c53e9d8704a3c1591",parent_tree:"1af00bf851f6dd3f77ca1507a96a1f75802b28de",
  finding:{path:history+"/finding.json",...finding.pin},operations,
  program_before_after:["restore_inputs.py","run_first_official.py"].map(path=>({path,before:parentFiles[path].pin,after:files[path].pin})),
  plan_before:parentFiles["plan.json"].pin,plan_after:files["plan.json"].pin,plan_changed_fields:["restorer_sha256"],
  semantic_program_operations:2,width_substitutions:5,dependent_plan_pin_operations:1,dependent_plan_pin_substitutions:1,
  prior_author_passes:10431,prior_author_passes_replayed:0,original_source_executed:false,
  mathematical_source_changed:false,saved_object_changed:false,protection_maps_changed:false,decoder_changed:false,
  source_only:true,execution_authorized:false,full_kernel_acceptance:false,P196:"UNRESOLVED"
 };
 setJSON("git_identifier_width_correction.json",correction);
 return {files,operations,beforePaths,history,changedDigests,correction};
}
