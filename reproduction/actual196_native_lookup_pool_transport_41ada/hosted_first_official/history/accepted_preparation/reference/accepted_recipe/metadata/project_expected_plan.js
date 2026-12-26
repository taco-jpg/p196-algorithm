function projectSignedCaptureExpectedOfficial(F,C,frozen,H) {
 const fileMap={};
 for(const row of frozen.inventory.files)fileMap[row.path]={sha256:row.sha256,bytes:row.bytes};
 for(const name of ["frozen_inputs.json","freeze_actual_plan.py"]){
  const path=C.d+"/official_gate/"+name,pin=H(F[name]);
  if(Object.hasOwn(fileMap,path))throw Error("Metadata self-description collision");
  fileMap[path]={sha256:pin.sha256,bytes:pin.bytes};
 }
 const plan=JSON.parse(F["plan_seed.json"]);
 if(Object.keys(plan.files).length!==0)throw Error("Nonempty source plan seed");
 plan.files=Object.fromEntries(Object.keys(fileMap).sort().map(k=>[k,fileMap[k]]));
 const planRaw=JSON.stringify(plan,null,2)+"\n";
 if(/[^\x00-\x7f]/.test(planRaw))throw Error("Unexpected non-ASCII JSON serialization");
 const planPin=H(planRaw),template=F["run_first_replay.py.template"];
 if(template.split("__ACTUAL_PLAN_SHA__").length!==2)throw Error("One runtime plan slot");
 const wrapper=template.replace("__ACTUAL_PLAN_SHA__",planPin.sha256);
 return {plan,planRaw,planPin,wrapper,wrapperPin:H(wrapper),files:fileMap,source_metadata_projection_only:true,freezer_calls:0,wrapper_calls:0};
}
