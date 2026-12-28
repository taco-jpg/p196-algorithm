"use strict";
module.exports=function buildCurrentController(base, args) {
  let text=base; const frames=[];
  const change=(id,before,after,count=1)=>{
    const actual=text.split(before).length-1;
    if(actual!==count)throw Error(id+": expected "+count+", got "+actual);
    text=text.split(before).join(after);frames.push({id,before,after,count});
  };
  const assignment=(name)=>{
    const at=base.indexOf(name+"="); if(at<0)throw Error(name+" absent");
    const open=base[at+name.length+1],close=open==="["?"]":"}";
    const end=base.indexOf("\n"+close+"\n",at); if(end<0)throw Error(name+" end absent");
    return base.slice(at,end+2);
  };
  const canonical=value=>JSON.stringify(value,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  change("current-description", 'Eight return-frontier modules over the literal129 plus three received accepted providers.', 'Seven remaining return-frontier modules over the literal132 plus one received accepted provider.');
  change("current-prefix",args.baselinePrefix,args.prefix);
  change("selected-modules",assignment("EXPECTED_MODULES"),"EXPECTED_MODULES="+JSON.stringify(args.targets.map(t=>t.module),null,1));
  change("selected-endpoints",assignment("EXPECTED_ENDPOINTS"),"EXPECTED_ENDPOINTS="+JSON.stringify(args.targets.flatMap(t=>t.endpoints),null,1));
  change("provider-order-extension","EXPECTED_OLD_MODULES=EXPECTED_UNION129_MODULES+EXPECTED_UPPER_FOURTH_THREE_MODULES",
    'EXPECTED_UNION132_MODULES=EXPECTED_UNION129_MODULES+EXPECTED_UPPER_FOURTH_THREE_MODULES\nEXPECTED_ZERO_ARM_INCOMING_MODULES=["P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"]\nEXPECTED_ZERO_ARM_INCOMING_CASES=["run-52385031878"]\nEXPECTED_OLD_MODULES=EXPECTED_UNION132_MODULES+EXPECTED_ZERO_ARM_INCOMING_MODULES');
  const oldTarget=base.match(/^TARGET_DESCRIPTOR_SHA="([a-f0-9]{64})"$/m)[0];
  change("current-target-descriptor",oldTarget,'TARGET_DESCRIPTOR_SHA="'+args.H(canonical(args.targets)).sha256+'"');
  if(!args.ready)change("current-data-not-ready","RECOVERY_INPUTS_READY=True","RECOVERY_INPUTS_READY=False");
  change("current-input-pins",assignment("INPUT_PINS"),"INPUT_PINS="+JSON.stringify(args.inputPins,null,1));
  const extra=["PROVIDER_UNION133.json","restore_received_zero_arm_incoming.py","EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json","received-zero-arm-incoming-groups/run-52385031878/CASE.json"];
  for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
    const old=assignment(name),items=JSON.parse(old.slice(name.length+1));
    const keep=items.filter(p=>!p.startsWith("sources/")&&!p.startsWith("source-reviews/"));
    const selected=args.targets.flatMap(t=>[t.source_path.slice(args.prefix.length+1),t.audit_path.slice(args.prefix.length+1),t.original_source_review.local_file]);
    change("current-"+name,old,name+"="+JSON.stringify(keep.concat(extra,selected),null,1));
  }
  change("fixed-scope-schema","p196-next-eight-return-frontier-fixed-scope-v1","p196-next-seven-return-frontier-fixed-scope-v1");
  change("control-schema","p196-next-eight-return-frontier-control-review-v1","p196-next-seven-return-frontier-control-review-v1");
  change("project-schema","p196-next-eight-return-frontier-project-closure-v1","p196-next-seven-return-frontier-project-closure-v1");
  change("source-schema-allowlist","p196-next-eight-source-review-schema-allowlist-v1","p196-next-seven-source-review-schema-allowlist-v1");
  change("new-module-counts",'"new_module_count"]==8','"new_module_count"]==7',4);
  change("new-endpoint-counts",'"new_endpoint_count"]==21','"new_endpoint_count"]==16',4);
  change("new-stage-counts",'"new_native_stages"]==24','"new_native_stages"]==21',3);
  change("scope-provider-count",'scope["old_module_count"]==scope["provider_union_count"]==132','scope["old_module_count"]==scope["provider_union_count"]==133');
  change("scope-ready-count",'scope["portable_provider_ready_count"]==132','scope["portable_provider_ready_count"]==133');
  change("review-provider-count",'review["old_module_count"]==132','review["old_module_count"]==133');
  change("project-provider-count",'project["old_module_count"]==132','project["old_module_count"]==133');
  change("scope-new-receiving-latch",'    assert scope["origin_cache_snapshot_binding_pending"] is False',
    '    assert scope["received_zero_arm_incoming_restoration_binding_pending"] is False, "BLOCKED: accepted zero-arm incoming receiving is incomplete"\n    assert scope["origin_cache_snapshot_binding_pending"] is False');
  change("scope-current-pending-list",'scope["pending132_dependencies"]==[]','scope["pending132_dependencies"]==scope["pending133_dependencies"]==[]');
  change("scope-seven-label","fixed eight-module scope is not frozen","fixed seven-module scope is not frozen");
  change("current-review-receiving-claims",'    assert review["accepted_upper_fourth_three_import_only"] is True',
    '    assert review["accepted_upper_fourth_three_import_only"] is True\n    assert review["base132_restoration_preserved"] is True\n    assert review["received_zero_arm_incoming_ready"] is True\n    assert review["accepted_zero_arm_incoming_import_only"] is True');
  change("current-complete-union-role",'"complete_provider_union": "PROVIDER_UNION132.json"','"complete_provider_union": "PROVIDER_UNION133.json"');
  change("current-four-additional-roles",'"received_upper_fourth_case_523627": "received-upper-fourth-groups/run-52362779322/CASE.json"\n',
    '"received_upper_fourth_case_523627": "received-upper-fourth-groups/run-52362779322/CASE.json",\n        "base132_provider_union": "PROVIDER_UNION132.json",\n        "received_zero_arm_incoming_restorer": "restore_received_zero_arm_incoming.py",\n        "received_zero_arm_incoming_restoration_plan": "EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json",\n        "received_zero_arm_incoming_case_523850": "received-zero-arm-incoming-groups/run-52385031878/CASE.json"\n');
  const clone=value=>{
    const terms={
      "EXTRA_RECEIVED_UPPER_FOURTH_THREE":"EXTRA_RECEIVED_ZERO_ARM_INCOMING",
      "VERIFIED_RECEIVED_UPPER_FOURTH_THREE":"VERIFIED_RECEIVED_ZERO_ARM_INCOMING",
      "EXPECTED_UPPER_FOURTH_THREE":"EXPECTED_ZERO_ARM_INCOMING",
      "received_upper_fourth_three":"received_zero_arm_incoming",
      "received-upper-fourth-groups":"received-zero-arm-incoming-groups",
      "received-upper-fourth-three":"received-zero-arm-incoming",
      "EXPECTED_UNION129_MODULES":"EXPECTED_UNION132_MODULES",
      "PROVIDER_UNION129":"PROVIDER_UNION132","PROVIDER_UNION132":"PROVIDER_UNION133",
      "union129":"union132","union132":"union133","by132":"by133",
      "old129_snapshot":"old132_snapshot","restoration129":"restoration132","history129":"history132","uf_":"zi_"
    };
    let out=value.replace(new RegExp(Object.keys(terms).sort((a,b)=>b.length-a.length).join("|"),"g"),m=>terms[m]);
    return out.replace(/\b(129|132|258|264|24|6|3)\b/g,m=>({"129":"132","132":"133","258":"264","264":"266","24":"10","6":"2","3":"1"})[m]);
  };
  const ufStart=base.indexOf('    uf_plan=json.loads((HERE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json").read_text())');
  const ufEnd=base.indexOf("    provider_union=union132\n",ufStart)+"    provider_union=union132\n".length;
  const ufBlock=base.slice(ufStart,ufEnd);
  if(ufStart<0||!ufBlock.endsWith("    provider_union=union132\n"))throw Error("preflight append source");
  change("literal132-preflight-order",'union132["order"]==EXPECTED_OLD_MODULES and union132["order"][129:]',
    'union132["order"]==EXPECTED_UNION132_MODULES and union132["order"][129:]');
  change("zero-arm-preflight-append","    provider_union=union132\n","    provider_union=union132\n"+clone(ufBlock));
  change("seven-source-review-index","len(EXPECTED_MODULES)==8","len(EXPECTED_MODULES)==7");
  change("preflight-current-provider-total",'"provider_union_count":132,','"provider_union_count":133,',2);
  change("dependency-context-current-old-total",'"old_module_count":132,','"old_module_count":133,');
  change("dependency-current-extra-count",'"received_upper_fourth_three_provider_count":3,','"received_upper_fourth_three_provider_count":3,"received_zero_arm_incoming_provider_count":1,',2);
  const restoreStart=base.indexOf("    old129_snapshot=canonical_json(old)\n");
  const restoreEnd=base.indexOf("    assert len(old)==132 and len(old)*2==264 and set(old)==set(EXPECTED_OLD_MODULES)\n",restoreStart)+
    "    assert len(old)==132 and len(old)*2==264 and set(old)==set(EXPECTED_OLD_MODULES)\n".length;
  const restoreBlock=base.slice(restoreStart,restoreEnd);
  if(restoreStart<0||!restoreBlock.startsWith("    old129_snapshot"))throw Error("restore append source");
  change("literal132-restoration-order",'len(by132)==132 and union132["order"]==EXPECTED_OLD_MODULES',
    'len(by132)==132 and union132["order"]==EXPECTED_UNION132_MODULES');
  change("zero-arm-restoration-append","    assert len(old)==132 and len(old)*2==264 and set(old)==set(EXPECTED_OLD_MODULES)\n",
    "    assert len(old)==132 and len(old)*2==264 and set(old)==set(EXPECTED_UNION132_MODULES)\n"+clone(restoreBlock));
  change("current-dependency-count","len(dependencies)==132","len(dependencies)==133");
  change("dependency-context-union-pin",'"provider_union_sha256":digest(HERE/"PROVIDER_UNION132.json")',
    '"provider_union_sha256":digest(HERE/"PROVIDER_UNION133.json")');
  const contextStart=base.indexOf('            "history129_provider_union_sha256":digest(HERE/"PROVIDER_UNION129.json"),');
  const contextEnd=base.indexOf('            "received_original_validator_sha256"',contextStart);
  const contextBlock=base.slice(contextStart,contextEnd);
  change("zero-arm-dependency-context-pins",contextBlock,contextBlock+clone(contextBlock));
  change("dependency-context-pair-count",'"source_object_files":264,"lake_trace_synthesized":False','"source_object_files":266,"lake_trace_synthesized":False');
  change("native-current-provider-count",'self.bound["old_module_count"]==self.bound["provider_union_count"]==132 and len(self.bound["dependencies"])==132',
    'self.bound["old_module_count"]==self.bound["provider_union_count"]==133 and len(self.bound["dependencies"])==133');
  change("native-current-pair-count",'self.bound["source_object_files"]==264','self.bound["source_object_files"]==266');
  change("native-current-union-pin",'self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION132.json")',
    'self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION133.json")');
  const ctorStart=base.indexOf('        assert self.bound["history129_provider_union_sha256"]');
  const ctorEnd=base.indexOf('        final_union=json.loads((HERE/"PROVIDER_UNION132.json").read_text())',ctorStart);
  const ctorBlock=base.slice(ctorStart,ctorEnd);
  change("zero-arm-native-custody-append",ctorBlock,ctorBlock+clone(ctorBlock));
  change("native-final-current-union",'final_union=json.loads((HERE/"PROVIDER_UNION132.json").read_text())',
    'final_union=json.loads((HERE/"PROVIDER_UNION133.json").read_text())');
  change("native-final-current-count","len(by_final)==132","len(by_final)==133");
  change("native-result-union-append","t1926_result,f4_result,uf_result):","t1926_result,f4_result,uf_result,zi_result):");
  change("native-exact-stage-module-count","len(self.receipts)==24 and len(self.accepted)==8","len(self.receipts)==21 and len(self.accepted)==7");
  change("native-exact-endpoint-count",'"endpoint_count":21,"explicit_imported_types":21','"endpoint_count":16,"explicit_imported_types":16');
  change("native-exact-process-count",'"strict_compilations":8,"official_same_object_replays":8,"native_processes":24',
    '"strict_compilations":7,"official_same_object_replays":7,"native_processes":21');
  change("native-old-source-object-count",'"old_source_object_files_unchanged":264','"old_source_object_files_unchanged":266');
  let inverse=text;
  for(const f of frames.slice().reverse()){
    if(inverse.split(f.after).length-1!==f.count)throw Error("inverse ambiguity "+f.id);
    inverse=inverse.split(f.after).join(f.before);
  }
  if(inverse!==base)throw Error("whole controller inverse");
  return {text,frames,targetDescriptorSha:args.H(canonical(args.targets)).sha256,inputPins:args.inputPins};
};
