
function buildController(baseline,scope,pins,ready){
 const frames=[];
 const rep=(s,before,after,label)=>{if(before===after)return s;const n=s.split(before).length-1;if(n!==1)throw Error(label+" occurrences "+n);frames.push({label,before,after});return s.replace(before,after);};
 const shift=s=>s.replace(/(?<!\d)123(?!\d)/g,"__SHIFT_124__").replace(/(?<!\d)122(?!\d)/g,"123").replace(/__SHIFT_124__/g,"124").replace(/(?<!\d)246(?!\d)/g,"__SHIFT_248__").replace(/(?<!\d)244(?!\d)/g,"246").replace(/__SHIFT_248__/g,"248").replaceAll("TASK16","TASK32").replaceAll("Task16","Task32").replaceAll("task16","task32").replaceAll("t16_","t32_").replaceAll("52229843513","52250630316").replaceAll("p196-next2-received-task32","p196-next1-received-task32");
 const fn=(s,name)=>{const start=s.indexOf("def "+name+"(");const next=s.indexOf("\ndef ",start+1);return s.slice(start,next<0?s.length:next+1);};
 let s=baseline;
 s=rep(s,'"""Inactive two return-cut modules with 123 import-only providers; actual Task16 receiving is required."""','"""One repaired return-cut module over 124 import-only providers; actual Task32 receiving is required."""',"module purpose");
 const oldPrefix="research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation",prefix="research/checkpoints/actual196-next-one-one-six-return-cut-union124-native-preparation";
 s=rep(s,'SOURCE_PACKET="'+oldPrefix+'"','SOURCE_PACKET="'+prefix+'"',"source packet");
 const constant=(name,value)=>{const m=s.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\}|[^\\n]+)","m"));if(!m)throw Error("constant "+name);s=rep(s,m[0],name+"="+value,"constant "+name);};
 constant("EXPECTED_MODULES",JSON.stringify(scope.targets.map(x=>x.module),null,1));
 constant("EXPECTED_ENDPOINTS",JSON.stringify(scope.targets.flatMap(x=>x.endpoints),null,1));
 s=rep(s,"EXPECTED_OLD_MODULES=EXPECTED_UNION122_MODULES+EXPECTED_TASK16_MODULES",
 'EXPECTED_UNION123_MODULES=EXPECTED_UNION122_MODULES+EXPECTED_TASK16_MODULES\nEXPECTED_TASK32_MODULES=["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"]\nEXPECTED_TASK32_CASES=["run-52250630316"]\nEXPECTED_OLD_MODULES=EXPECTED_UNION123_MODULES+EXPECTED_TASK32_MODULES',"import-only Task32 order");
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 constant("TARGET_DESCRIPTOR_SHA",JSON.stringify(H(JSON.stringify(sort(scope.targets))).sha256));
 constant("RECOVERY_INPUTS_READY",ready?"True":"False");
 constant("INPUT_PINS",JSON.stringify(pins,null,1).replace(/\bnull\b/g,"None"));
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const m=s.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])","m"));let rows=JSON.parse(m[1]);
  rows=rows.filter(x=>x!=="sources/OneSixFourteenEightIncoming.lean.txt"&&x!=="sources/ImportedAudit2.lean.txt"&&!x.startsWith("source-reviews/OneSixFourteenEightIncoming/"));
  for(const x of ["PROVIDER_UNION124.json","restore_received_task32.py","EXTRA_RECEIVED_TASK32_PLAN.json","received-task32-groups/run-52250630316/CASE.json"])if(!rows.includes(x))rows.push(x);
  constant(name,JSON.stringify(rows,null,1));
 }
 const selected=x=>x.replaceAll("p196-next-two-union123","p196-next-one-union124")
   .replaceAll('["new_module_count"]==2','["new_module_count"]==1').replaceAll('["new_endpoint_count"]==5','["new_endpoint_count"]==4')
   .replaceAll('["new_native_stages"]==6','["new_native_stages"]==3').replaceAll('["old_module_count"]==123','["old_module_count"]==124')
   .replaceAll('["provider_union_count"]==123','["provider_union_count"]==124').replaceAll('["portable_provider_ready_count"]==123','["portable_provider_ready_count"]==124')
   .replaceAll('"pending123_dependencies"','"pending124_dependencies"').replaceAll("fixed NEXT2 scope","fixed NEXT1 scope");
 let old=fn(s,"load_scope"),n=selected(old);
 n=n.replace('    assert scope["received_task16_restoration_binding_pending"] is False, "BLOCKED: accepted Task16 receiving is incomplete"\n',
 '    assert scope["received_task16_restoration_binding_pending"] is False, "BLOCKED: accepted Task16 receiving is incomplete"\n    assert scope["received_task32_restoration_binding_pending"] is False, "BLOCKED: accepted Task32 receiving is incomplete"\n');
 s=rep(s,old,n,"load_scope current one-target guards");
 old=fn(s,"bind_control_review");n=selected(old);
 n=n.replace('    assert review["accepted_task16_import_only"] is True\n','    assert review["accepted_task16_import_only"] is True\n    assert review["base123_restoration_preserved"] is True\n    assert review["received_task32_ready"] is True\n    assert review["accepted_task32_import_only"] is True\n');
 n=n.replace('"complete_provider_union": "PROVIDER_UNION123.json"','"complete_provider_union": "PROVIDER_UNION124.json"');
 n=n.replace('        "received_task16_case_522298": "received-task16-groups/run-52229843513/CASE.json"\n','        "received_task16_case_522298": "received-task16-groups/run-52229843513/CASE.json",\n        "base123_provider_union": "PROVIDER_UNION123.json",\n        "received_task32_restorer": "restore_received_task32.py",\n        "received_task32_restoration_plan": "EXTRA_RECEIVED_TASK32_PLAN.json",\n        "received_task32_case_522506": "received-task32-groups/run-52250630316/CASE.json"\n');
 s=rep(s,old,n,"control report current counts and Task32 roles");
 old=fn(s,"preflight");n=selected(old);
 const pb=old.slice(old.indexOf('    t16_plan='),old.indexOf('    provider_union=union123')+'    provider_union=union123\n'.length);
 if(!pb.includes('t16_plan["provider_count_before"]==122'))throw Error("Task16 preflight boundary");
 n=n.replace(pb,pb.replaceAll('union123["order"]==EXPECTED_OLD_MODULES','union123["order"]==EXPECTED_UNION123_MODULES')+shift(pb));
 n=n.replace('0<=index<len(EXPECTED_MODULES)==2','0<=index<len(EXPECTED_MODULES)==1');
 n=n.replace('"provider_union_count":123,','"provider_union_count":124,').replace('"received_task16_provider_count":1,','"received_task16_provider_count":1,"received_task32_provider_count":1,');
 s=rep(s,old,n,"preflight full current provider projection and only Task33");

 old=fn(s,"prepare");n=old;
 const pa=old.indexOf('    old122_snapshot=canonical_json(old)'),pz=old.indexOf('    provider=provider_module()',pa),block=old.slice(pa,pz);
 if(!block.includes('    assert len(old)==123'))throw Error("Task16 prepare boundary");
 n=n.replace(block,block.replaceAll('==EXPECTED_OLD_MODULES','==EXPECTED_UNION123_MODULES').replaceAll('set(EXPECTED_OLD_MODULES)','set(EXPECTED_UNION123_MODULES)')+shift(block));
 n=n.replace('assert len(dependencies)==123','assert len(dependencies)==124');
 n=n.replace('"provider_union_sha256":digest(HERE/"PROVIDER_UNION123.json")','"provider_union_sha256":digest(HERE/"PROVIDER_UNION124.json")');
 const marker='            "received_task16_case_sha256":{case:digest(HERE/"received-task16-groups"/case/"CASE.json") for case in EXPECTED_TASK16_CASES},\n';
 n=n.replace(marker,marker+'            "history123_provider_union_sha256":digest(HERE/"PROVIDER_UNION123.json"),\n            "received_task32_restorer_sha256":digest(HERE/"restore_received_task32.py"),\n            "received_task32_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK32_PLAN.json"),\n            "received_task32_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK32_RESULT.json"),\n            "received_task32_case_sha256":{case:digest(HERE/"received-task32-groups"/case/"CASE.json") for case in EXPECTED_TASK32_CASES},\n');
 n=n.replace('"old_module_count":123,"provider_union_count":123','"old_module_count":124,"provider_union_count":124').replace('"source_object_files":246,"lake_trace_synthesized"','"source_object_files":248,"lake_trace_synthesized"').replace('"received_task16_provider_count":1,','"received_task16_provider_count":1,"received_task32_provider_count":1,');
 s=rep(s,old,n,"prepare append only received Task32 and retain all123");
 const ca=s.indexOf('    def __init__('),cz=s.indexOf('    def sources(',ca);old=s.slice(ca,cz);n=old;
 const ia=old.indexOf('        assert self.bound["received_task16_provider_count"]'),iz=old.indexOf('        final_union=',ia),ib=old.slice(ia,iz);
 if(!ib.includes('set(EXPECTED_TASK16_MODULES)'))throw Error("Task16 init boundary");
 n=n.replace(ib,ib+shift(ib));
 n=n.replace('self.bound["provider_union_count"]==123 and len(self.bound["dependencies"])==123','self.bound["provider_union_count"]==124 and len(self.bound["dependencies"])==124');
 n=n.replace('self.bound["source_object_files"]==246','self.bound["source_object_files"]==248');
 n=n.replace('self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION123.json")','self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION124.json")');
 n=n.replace('final_union=json.loads((HERE/"PROVIDER_UNION123.json").read_text())','final_union=json.loads((HERE/"PROVIDER_UNION124.json").read_text())').replace('len(by_final)==123','len(by_final)==124');
 n=n.replace('sf_result,n119_result,t16_result):','sf_result,n119_result,t16_result,t32_result):');
 s=rep(s,old,n,"NativeGate verify124 installed imports");
 const ea=s.indexOf('    def execute('),ez=s.indexOf('\ndef execute(',ea);old=s.slice(ea,ez);n=old;
 n=n.replace('len(self.receipts)==6 and len(self.accepted)==2','len(self.receipts)==3 and len(self.accepted)==1')
 .replace('"endpoint_count":5','"endpoint_count":4').replace('"explicit_imported_types":5','"explicit_imported_types":4')
 .replace('"strict_compilations":2','"strict_compilations":1').replace('"official_same_object_replays":2','"official_same_object_replays":1').replace('"native_processes":6','"native_processes":3')
 .replace('"old_source_object_files_unchanged":246','"old_source_object_files_unchanged":248');
 s=rep(s,old,n,"NativeGate final one-module acceptance counts");
 return {source:s,frames};
}

