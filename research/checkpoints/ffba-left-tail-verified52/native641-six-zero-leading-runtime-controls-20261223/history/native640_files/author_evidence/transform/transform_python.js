(function transformNative640Controls(input) {
 const output={},replacements={};
 function apply(file,entries) {
  let t=input.previous[file];if(typeof t!=="string")throw Error("Missing:"+file);
  for(const [old,replacement,expected] of entries) {
   const positions=[];let at=0;while((at=t.indexOf(old,at))>=0){positions.push(at);at+=old.length;}
   if(!positions.length||(expected!==undefined&&positions.length!==expected))throw Error("Replacement count:"+file+":"+old+":"+positions.length);
   let out="",last=0;const after_positions=[];
   for(const p of positions){out+=t.slice(last,p);after_positions.push(out.length);out+=replacement;last=p+old.length;}out+=t.slice(last);
   (replacements[file]??=[]).push({old,replacement,occurrences:positions.length,before_positions:positions,after_positions});
   t=out;
  }
  let inverse=t;
  for(const r of replacements[file].slice().reverse())for(const p of r.after_positions.slice().reverse()){
   if(inverse.slice(p,p+r.replacement.length)!==r.replacement)throw Error("Inverse anchor");
   inverse=inverse.slice(0,p)+r.old+inverse.slice(p+r.replacement.length);
  }
  if(inverse!==input.previous[file])throw Error("Whole inverse:"+file);
  output[file]=t;
 }
 apply("run_new_targets.py",[
 ['PLAN_SHA = "'+input.oldPlanSha+'"','PLAN_SHA = "'+input.planSha+'"',1],
 ['CORE_SHA = "'+input.oldCoreSha+'"','CORE_SHA = "'+input.coreSha+'"',1],
 ["p196-native639-","p196-native640-"],["original637","original639"],["Original637","Original639"],
 ["ORIGINAL637_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["copy637","copy639"],["selected320","selected321"],["Selected320","Selected321"],["SELECTED320","SELECTED321"],
 ["all320_and39","all321_and38"],["all320_provider","all321_provider"],["run39","run38"],
 ["exact39","exact38"],["Exact39","Exact38"],["Incomplete39","Incomplete38"],["PASS_39_","PASS_38_"],
 ["and239","and235"],["== 654","== 655"],
 ['"accepted_catalog_unchanged": 654','"accepted_catalog_unchanged": 655'],
 ['"selected_accepted_pairs": 320','"selected_accepted_pairs": 321'],
 ['"provider_union_pairs": 320','"provider_union_pairs": 321'],['"new_target_count": 39','"new_target_count": 38'],
 ['"expected_audit_count": 239','"expected_audit_count": 235'],
 ["== 320","== 321"],["== 39","== 38"],["== 239","== 235"],["== 234989556","== 237176409"],["== 640","== 642"]]);
 apply("restore_runtime36.py",[
 ['PLAN_SHA = "'+input.oldPlanSha+'"','PLAN_SHA = "'+input.planSha+'"',1],
 ["p196-native639-","p196-native640-"],["original637","original639"],
 ["ORIGINAL637_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP"],
 ["copy637","copy639"],["selected320","selected321"],["== 654","== 655"],
 ["accepted_catalog_unchanged=654","accepted_catalog_unchanged=655"],
 ['rec["transport_artifact_id"] = 17951717523','rec["transport_artifact_id"] = 17955377833',1]]);
 apply("validate_static.py",[
 ["p196-native639-","p196-native640-"],["original637","original639"],["selected320","selected321"]]);
 return {output,replacements,full_inverse_verified:true};
})