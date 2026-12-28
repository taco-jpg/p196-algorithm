"use strict";
module.exports=function buildNextTwoController(base,args){
 let text=base;const frames=[];
 const change=(id,before,after,count=1)=>{
  const found=text.split(before).length-1;if(found!==count)throw Error(id+": expected "+count+", got "+found);
  text=text.split(before).join(after);frames.push({id,before,after,count});
 };
 const assignment=name=>{
  const at=base.indexOf(name+"=");if(at<0)throw Error("missing "+name);
  const open=base[at+name.length+1],close=open==="["?"]":"}",end=base.indexOf("\n"+close+"\n",at);
  if(end<0)throw Error("assignment end "+name);return base.slice(at,end+2);
 };
 const canonical=value=>JSON.stringify(value,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const modules=[
  "P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction",
  "P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming",
  "P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction",
  "P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier",
  "P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound"
 ];
 if(args.targets.length!==2||args.targets.flatMap(t=>t.endpoints).length!==3)throw Error("Fixed2/3 targets");
 change("current-description","Seven remaining return-frontier modules over the literal132 plus one received accepted provider.","Two remaining return-frontier modules over the literal133 plus five received accepted providers.");
 change("current-prefix",args.baselinePrefix,args.prefix);
 change("selected-modules",assignment("EXPECTED_MODULES"),"EXPECTED_MODULES="+JSON.stringify(args.targets.map(t=>t.module),null,1));
 change("selected-endpoints",assignment("EXPECTED_ENDPOINTS"),"EXPECTED_ENDPOINTS="+JSON.stringify(args.targets.flatMap(t=>t.endpoints),null,1));
 change("provider-order-extension","EXPECTED_OLD_MODULES=EXPECTED_UNION132_MODULES+EXPECTED_ZERO_ARM_INCOMING_MODULES",
  "EXPECTED_UNION133_MODULES=EXPECTED_UNION132_MODULES+EXPECTED_ZERO_ARM_INCOMING_MODULES\nEXPECTED_RETURN_FRONTIER_FIVE_MODULES="+JSON.stringify(modules,null,1)+'\nEXPECTED_RETURN_FRONTIER_FIVE_CASES=["run-52400079200"]\nEXPECTED_OLD_MODULES=EXPECTED_UNION133_MODULES+EXPECTED_RETURN_FRONTIER_FIVE_MODULES');
 const oldDescriptor=base.match(/^TARGET_DESCRIPTOR_SHA="[a-f0-9]{64}"$/m);if(!oldDescriptor)throw Error("Target descriptor");
 change("current-target-descriptor",oldDescriptor[0],'TARGET_DESCRIPTOR_SHA="'+args.H(canonical(args.targets)).sha256+'"');
 if(!args.ready)change("conditional-data-latch","RECOVERY_INPUTS_READY=True","RECOVERY_INPUTS_READY=False");
 change("current-input-pins",assignment("INPUT_PINS"),"INPUT_PINS="+JSON.stringify(args.inputPins,null,1));
 const extra=["PROVIDER_UNION138.json","restore_received_return_frontier_five.py","EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json","received-return-frontier-five-groups/run-52400079200/CASE.json"];
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const old=assignment(name),items=JSON.parse(old.slice(name.length+1));
  const retained=items.filter(p=>!p.startsWith("sources/")&&!p.startsWith("source-reviews/"));
  const selected=args.targets.flatMap(t=>[t.source_path.slice(args.prefix.length+1),t.audit_path.slice(args.prefix.length+1),t.original_source_review.local_file]);
  const current=retained.concat(extra,selected);
  if(new Set(current).size!==current.length)throw Error("duplicate "+name);
  change("current-"+name,old,name+"="+JSON.stringify(current,null,1));
 }
 for(const [id,before,after]of [
  ["fixed-scope-schema","p196-next-seven-return-frontier-fixed-scope-v1","p196-next-two-return-frontier-fixed-scope-v1"],
  ["current-control-schema","p196-next-seven-return-frontier-control-review-v1","p196-next-two-return-frontier-control-review-v1"],
  ["current-project-schema","p196-next-seven-return-frontier-project-closure-v1","p196-next-two-return-frontier-project-closure-v1"],
  ["source-schema-allowlist","p196-next-seven-source-review-schema-allowlist-v1","p196-next-two-source-review-schema-allowlist-v1"]
 ])change(id,before,after);
 change("module-counts",'"new_module_count"]==7','"new_module_count"]==2',4);
 change("endpoint-counts",'"new_endpoint_count"]==16','"new_endpoint_count"]==3',4);
 change("stage-counts",'"new_native_stages"]==21','"new_native_stages"]==6',3);
 change("scope-provider-total",'scope["old_module_count"]==scope["provider_union_count"]==133','scope["old_module_count"]==scope["provider_union_count"]==138');
 change("scope-ready-total",'scope["portable_provider_ready_count"]==133','scope["portable_provider_ready_count"]==138');
 change("review-provider-total",'review["old_module_count"]==133','review["old_module_count"]==138');
 change("project-provider-total",'project["old_module_count"]==133','project["old_module_count"]==138');
 change("scope-receiving-latch",'    assert scope["origin_cache_snapshot_binding_pending"] is False',
  '    assert scope["received_return_frontier_five_restoration_binding_pending"] is False, "BLOCKED: accepted return-frontier five receiving is incomplete"\n    assert scope["origin_cache_snapshot_binding_pending"] is False');
 change("scope-pending-list",'scope["pending133_dependencies"]==[]','scope["pending133_dependencies"]==scope["pending138_dependencies"]==[]');
 change("fixed-two-label","fixed seven-module scope is not frozen","fixed two-module scope is not frozen");
 change("current-review-claims",'    assert review["accepted_zero_arm_incoming_import_only"] is True',
  '    assert review["accepted_zero_arm_incoming_import_only"] is True\n    assert review["base133_restoration_preserved"] is True\n    assert review["received_return_frontier_five_ready"] is True\n    assert review["accepted_return_frontier_five_import_only"] is True');
 change("current-complete-union-role",'"complete_provider_union": "PROVIDER_UNION133.json"','"complete_provider_union": "PROVIDER_UNION138.json"');
 change("current-extra-four-roles",'"received_zero_arm_incoming_case_523850": "received-zero-arm-incoming-groups/run-52385031878/CASE.json"\n',
  '"received_zero_arm_incoming_case_523850": "received-zero-arm-incoming-groups/run-52385031878/CASE.json",\n        "base133_provider_union": "PROVIDER_UNION133.json",\n        "received_return_frontier_five_restorer": "restore_received_return_frontier_five.py",\n        "received_return_frontier_five_restoration_plan": "EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json",\n        "received_return_frontier_five_case_524000": "received-return-frontier-five-groups/run-52400079200/CASE.json"\n');
 const clone=value=>{
  const terms={
   "EXTRA_RECEIVED_ZERO_ARM_INCOMING":"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE",
   "VERIFIED_RECEIVED_ZERO_ARM_INCOMING":"VERIFIED_RECEIVED_RETURN_FRONTIER_FIVE",
   "EXPECTED_ZERO_ARM_INCOMING":"EXPECTED_RETURN_FRONTIER_FIVE",
   "received_zero_arm_incoming":"received_return_frontier_five",
   "received-zero-arm-incoming-groups":"received-return-frontier-five-groups",
   "received-zero-arm-incoming":"received-return-frontier-five",
   "EXPECTED_UNION132_MODULES":"EXPECTED_UNION133_MODULES",
   "PROVIDER_UNION132":"PROVIDER_UNION133","PROVIDER_UNION133":"PROVIDER_UNION138",
   "union132":"union133","union133":"union138","by133":"by138",
   "old132_snapshot":"old133_snapshot","restoration132":"restoration133","history132":"history133","zi_":"rf5_"
  };
  let out=value.replace(new RegExp(Object.keys(terms).sort((a,b)=>b.length-a.length).join("|"),"g"),x=>terms[x]);
  out=out.replace(/\b(132|133|264|266)\b/g,x=>({"132":"133","133":"138","264":"266","266":"276"})[x]);
  out=out.replace(/("source_object_files_added"\]|"source_object_files"\])==2\b/g,"$1==10")
   .replace(/"extra_provider_count"\]==1\b/g,'"extra_provider_count"]==5')
   .replace(/"selected_member_count"\]==10\b/g,'"selected_member_count"]==38')
   .replace(/"received_return_frontier_five_provider_count"\]==1\b/g,'"received_return_frontier_five_provider_count"]==5');
  return out;
 };
 const slice=(start,end,includeEnd)=>{
  const a=base.indexOf(start),b=base.indexOf(end,a);if(a<0||b<0)throw Error("missing append block "+start);return base.slice(a,b+(includeEnd?end.length:0));
 };
 const preflight=slice('    zi_plan=json.loads((HERE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json").read_text())',"    provider_union=union133\n",true);
 change("literal133-preflight-order",'union133["order"]==EXPECTED_OLD_MODULES and union133["order"][132:]','union133["order"]==EXPECTED_UNION133_MODULES and union133["order"][132:]');
 change("new-five-preflight-append","    provider_union=union133\n","    provider_union=union133\n"+clone(preflight));
 change("two-source-review-indices","len(EXPECTED_MODULES)==7","len(EXPECTED_MODULES)==2");
 change("preflight-provider-total",'"provider_union_count":133,','"provider_union_count":138,',2);
 change("dependency-context-total",'"old_module_count":133,','"old_module_count":138,');
 change("dependency-extra-provider-count",'"received_zero_arm_incoming_provider_count":1,','"received_zero_arm_incoming_provider_count":1,"received_return_frontier_five_provider_count":5,',2);
 const restoration=slice("    old132_snapshot=canonical_json(old)\n","    assert len(old)==133 and len(old)*2==266 and set(old)==set(EXPECTED_OLD_MODULES)\n",true);
 change("literal133-restoration-order",'len(by133)==133 and union133["order"]==EXPECTED_OLD_MODULES','len(by133)==133 and union133["order"]==EXPECTED_UNION133_MODULES');
 change("new-five-restoration-append","    assert len(old)==133 and len(old)*2==266 and set(old)==set(EXPECTED_OLD_MODULES)\n",
  "    assert len(old)==133 and len(old)*2==266 and set(old)==set(EXPECTED_UNION133_MODULES)\n"+clone(restoration));
 change("current-dependency-count","len(dependencies)==133","len(dependencies)==138");
 change("dependency-union-pin",'"provider_union_sha256":digest(HERE/"PROVIDER_UNION133.json")','"provider_union_sha256":digest(HERE/"PROVIDER_UNION138.json")');
 const context=slice('            "history132_provider_union_sha256":digest(HERE/"PROVIDER_UNION132.json"),','            "received_original_validator_sha256"',false);
 change("new-five-context-pins",context,context+clone(context));
 change("current-pair-count",'"source_object_files":266,"lake_trace_synthesized":False','"source_object_files":276,"lake_trace_synthesized":False');
 change("native-provider-count",'self.bound["old_module_count"]==self.bound["provider_union_count"]==133 and len(self.bound["dependencies"])==133','self.bound["old_module_count"]==self.bound["provider_union_count"]==138 and len(self.bound["dependencies"])==138');
 change("native-pair-count",'self.bound["source_object_files"]==266','self.bound["source_object_files"]==276');
 change("native-union-pin",'self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION133.json")','self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION138.json")');
 const ctor=slice('        assert self.bound["history132_provider_union_sha256"]','        final_union=json.loads((HERE/"PROVIDER_UNION133.json").read_text())',false);
 change("new-five-native-custody",ctor,ctor+clone(ctor));
 change("native-final-union",'final_union=json.loads((HERE/"PROVIDER_UNION133.json").read_text())','final_union=json.loads((HERE/"PROVIDER_UNION138.json").read_text())');
 change("native-final-count","len(by_final)==133","len(by_final)==138");
 change("native-result-union-append","t1926_result,f4_result,uf_result,zi_result):","t1926_result,f4_result,uf_result,zi_result,rf5_result):");
 change("native-exact-stage-module-count","len(self.receipts)==21 and len(self.accepted)==7","len(self.receipts)==6 and len(self.accepted)==2");
 change("native-exact-endpoint-count",'"endpoint_count":16,"explicit_imported_types":16','"endpoint_count":3,"explicit_imported_types":3');
 change("native-exact-process-count",'"strict_compilations":7,"official_same_object_replays":7,"native_processes":21','"strict_compilations":2,"official_same_object_replays":2,"native_processes":6');
 change("native-old-pairs",'"old_source_object_files_unchanged":266','"old_source_object_files_unchanged":276');
 let inverse=text;for(const f of frames.slice().reverse()){const n=inverse.split(f.after).length-1;if(n!==f.count)throw Error("inverse ambiguity "+f.id);inverse=inverse.split(f.after).join(f.before);}
 if(inverse!==base)throw Error("whole controller inverse");
 return{text,frames,targetDescriptorSha:args.H(canonical(args.targets)).sha256,inputPins:args.inputPins};
};
