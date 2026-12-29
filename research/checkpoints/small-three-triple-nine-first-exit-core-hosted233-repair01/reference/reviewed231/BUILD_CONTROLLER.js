function buildSole231Controllers(B, C, H) {
  const need=(b,m)=>{if(!b)throw Error(m)};
  const inverse=(body,ops)=>ops.slice().reverse().reduce((s,o)=>{
    need(s.split(o.after).length-1===o.count,"inverse occurrences "+o.id);
    return s.split(o.after).join(o.before);
  },body);
  const apply=(body,ops,id,before,after,count=1)=>{
    need(before!==after,"empty delta "+id);
    need(body.split(before).length-1===count,"forward occurrences "+id);
    ops.push({id,before,after,count});
    return body.split(before).join(after);
  };
  const py=v=>{
    if(v===null)return "None";
    if(typeof v==="boolean")return v?"True":"False";
    if(typeof v==="string"||typeof v==="number")return JSON.stringify(v);
    if(Array.isArray(v))return "["+v.map(py).join(", ")+"]";
    return "{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";
  };
  const oldId=H.fingerprint(B.identity), newId=H.fingerprint(C.identity);
  const oldRunner=H.fingerprint(B.runner);
  need(C.selected.length===36&&new Set(C.selected).size===36,"sole231 selected36");
  need(JSON.parse(C.identity).objects.length===52,"sole231 historical52");
  need(C.target.module==="OneEightLow111SmallFourFiniteExit","target");
  need(C.target.source_imports.length===1&&C.target.source_imports[0]==="OneEightLow111SmallSurvivorSuccessor","sole228 import");
  const ro=[],wo=[];
  let r=B.runner;
  r=apply(r,ro,"01_docstring",
    '"""Sole generic228r1 private-proof repair with the same35 accepted providers; no provider replay, repository build, ref write, or credential use."""',
    '"""Sole generic231 finite-high-exit core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""');
  r=apply(r,ro,"02_packet",'PACKET = "research/checkpoints/small-low110-survivor-successor-core-hosted228-repair01"',
    "PACKET = "+JSON.stringify(C.root));
  r=apply(r,ro,"03_identity_binding",
    "PHYSICAL_CUSTODY = ("+oldId.bytes+', "'+oldId.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+oldId.git_blob_sha1+'"',
    "PHYSICAL_CUSTODY = ("+newId.bytes+', "'+newId.sha256+'")\nPHYSICAL_CUSTODY_GIT = "'+newId.git_blob_sha1+'"');
  const oldSelected=B.runner.match(/^SELECTED_PROVIDERS = .+$/m)[0];
  r=apply(r,ro,"04_selected36",oldSelected,"SELECTED_PROVIDERS = "+py(C.selected));
  r=apply(r,ro,"05_sole231_target_and_exact_queries",B.targetSpan,"TARGETS = "+py([C.target]));
  r=apply(r,ro,"06_historical52","len(recorded) == 51 and len({row[\"module\"] for row in recorded}) == 51",
    "len(recorded) == 52 and len({row[\"module\"] for row in recorded}) == 52");
  r=apply(r,ro,"07_selection36","len(SELECTED_PROVIDERS) == 35 and len(set(SELECTED_PROVIDERS)) == 35",
    "len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36");
  r=apply(r,ro,"08_carriers36","len(carriers) == 35 and len({row[\"module\"] for row in carriers}) == 35",
    "len(carriers) == 36 and len({row[\"module\"] for row in carriers}) == 36");
  r=apply(r,ro,"09_result_schema","p196-small-low110-survivor-successor-228r1-native-result-v1","p196-small-four-finite-high-exit-native231-result-v1");
  r=apply(r,ro,"10_restored36",'len(self.provider_paths) == 35, "Selected accepted providers did not all restore"',
    'len(self.provider_paths) == 36, "Selected accepted providers did not all restore"');
  r=apply(r,ro,"11_finalized36",'len(self.report["restored_accepted_objects"]) == 35',
    'len(self.report["restored_accepted_objects"]) == 36');
  r=apply(r,ro,"12_success_scope","PASS_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE","PASS_SMALL_FOUR_FINITE_HIGH_EXIT_CORE");
  r=apply(r,ro,"13_activation_scope","ROOT_APPROVED_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY",
    "ROOT_APPROVED_SMALL_FOUR_FINITE_HIGH_EXIT_CORE_ACCEPTED_OBJECTS_ONLY");
  r=apply(r,ro,"14_authority36",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 35',
    '"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36');
  r=apply(r,ro,"15_identity_filename","ACCEPTED_OBJECT_IDENTITIES_51.json","ACCEPTED_OBJECT_IDENTITIES_52.json");
  r=apply(r,ro,"16_identity_description","Pinned historical50 identities plus221 custody","Pinned historical51 identities plus actual228 custody");
  const newRunner=H.fingerprint(r);
  let w=B.workflow;
  w=apply(w,wo,"01_display_title","P196 sole small low110 survivor successor repair01 with admitted parent reuse","P196 sole small four finite high exit with admitted228 reuse");
  w=apply(w,wo,"02_packet_paths","research/checkpoints/small-low110-survivor-successor-core-hosted228-repair01",C.root,2);
  w=apply(w,wo,"03_scope_slug","p196-small-low110-survivor-successor-repair01","p196-small-four-finite-high-exit-core",5);
  w=apply(w,wo,"04_step_title","Verify the exact activated runner and the sole small low110 survivor successor repair01 core","Verify the exact activated runner and the sole small four finite high exit core");
  w=apply(w,wo,"05_exact_runner_pin",oldRunner.sha256,newRunner.sha256,2);
  w=apply(w,wo,"06_identity_filename","ACCEPTED_OBJECT_IDENTITIES_51.json","ACCEPTED_OBJECT_IDENTITIES_52.json",2);
  w=apply(w,wo,"07_exact_identity_pin",
    'assert len(custody)=='+oldId.bytes+' and hashlib.sha256(custody).hexdigest()=="'+oldId.sha256+'"',
    'assert len(custody)=='+newId.bytes+' and hashlib.sha256(custody).hexdigest()=="'+newId.sha256+'"');
  need(inverse(r,ro)===B.runner,"whole runner inverse");
  need(inverse(w,wo)===B.workflow,"whole workflow inverse");
  return {runner:r,workflow:w,runner_operations:ro,workflow_operations:wo,
    whole_runner_inverse:true,whole_workflow_inverse:true};
}
return {buildSole231Controllers};