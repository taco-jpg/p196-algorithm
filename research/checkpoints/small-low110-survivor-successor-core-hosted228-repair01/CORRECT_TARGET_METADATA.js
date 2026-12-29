function correct228TargetMetadata(pre,H,exactJsonDelta){
 const f={...pre},j=x=>JSON.stringify(x,null,2)+"\n",paths=["INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","LATE_ACTUAL228_LEDGER_DELTA.json"];
 for(const path of paths)f["reference/pre_target_metadata_correction/"+path]=pre[path];
 const targets=JSON.parse(pre["HOSTED_RUNNER.py"].match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]);
 const i=JSON.parse(pre["INPUT_BINDINGS.json"]),oldTargets=i.ordered_targets;i.ordered_targets=targets;
 f["INPUT_BINDINGS.json"]=j(i);
 const info={finding_by:"/root/uniform_gluing",scope:"Current ordered_targets retained the failed original source/provenance while runner TARGETS already selected the repaired source.",before_input:H.fingerprint(pre["INPUT_BINDINGS.json"]),after_input:H.fingerprint(f["INPUT_BINDINGS.json"]),only_primary_field:"ordered_targets",replacement_is_exact_current_runner_TARGETS:true,runner_workflow_source_changes:0,original_author_checks_missed_this_copy:true};
 const D=JSON.parse(pre["EXACT_CONTROLLER_DELTA.json"]);
 for(const x of D.metadata)if(x.current_path==="INPUT_BINDINGS.json"){
  const fresh=exactJsonDelta(f[x.baseline_path],f[x.current_path],H);
  for(const key of ["before","after","operations","key_orders"])x[key]=fresh[key];
 }
 D.current_target_metadata_correction=info;
 f["EXACT_CONTROLLER_DELTA.json"]=j(D);
 const L=JSON.parse(pre["LATE_ACTUAL228_LEDGER_DELTA.json"]);
 for(const x of L.metadata)if(x.current_path==="INPUT_BINDINGS.json"||x.current_path==="EXACT_CONTROLLER_DELTA.json"){
  const fresh=exactJsonDelta(f[x.baseline_path],f[x.current_path],H);
  for(const key of ["before","after","operations","key_orders"])x[key]=fresh[key];
 }
 L.current_target_copy_correction=info;
 L.qualification="This complete inverse also includes the later genuine-review ordered_targets correction. Its pre-correction full delta and one-field correction are retained separately.";
 f["LATE_ACTUAL228_LEDGER_DELTA.json"]=j(L);
 const changes=paths.map(path=>({baseline_path:"reference/pre_target_metadata_correction/"+path,current_path:path,...exactJsonDelta(pre[path],f[path],H)}));
 const fieldDiffs=[];
 const before=oldTargets[0],after=targets[0];
 for(const key of new Set([...Object.keys(before),...Object.keys(after)]))if(JSON.stringify(before[key])!==JSON.stringify(after[key]))fieldDiffs.push({key,before_present:Object.prototype.hasOwnProperty.call(before,key),after_present:Object.prototype.hasOwnProperty.call(after,key),...(Object.prototype.hasOwnProperty.call(before,key)?{before:before[key]}:{}),...(Object.prototype.hasOwnProperty.call(after,key)?{after:after[key]}:{})});
 f["TARGET_METADATA_CORRECTION.json"]=j({schema:"p196-228r1-peer-found-current-target-copy-repair-v1",...info,field_differences:fieldDiffs,metadata:changes,other_current_target_copies_must_match:true,source_native_control_suites_rerun:0,native:0});
 return {files:f,changes,field_differences:fieldDiffs,info};
}