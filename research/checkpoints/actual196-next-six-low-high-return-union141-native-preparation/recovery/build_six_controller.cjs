function patcher(original){let text=original;const frames=[];function replace(before,after,label,expected){if(before===after)return;const positions=[];let n=0;while((n=text.indexOf(before,n))>=0){positions.push(n);n+=before.length;}if(!positions.length||(expected!==undefined&&positions.length!==expected))throw Error("Frame count "+label+": "+positions.length);for(const at of positions.reverse()){text=text.slice(0,at)+after+text.slice(at+before.length);frames.push({label,at,before,after});}}return{replace,get text(){return text;},frames,verify(){let x=text;for(const f of [...frames].reverse()){if(x.slice(f.at,f.at+f.after.length)!==f.after)throw Error("Inverse "+f.label);x=x.slice(0,f.at)+f.before+x.slice(f.at+f.after.length);}if(x!==original)throw Error("Whole inverse");return true;}};}
function jsonConstant(text,name){const start=text.indexOf(name+"=")+name.length+1;if(start<name.length+1)throw Error("Missing constant "+name);let i=start,depth=0,str=false,esc=false;for(;i<text.length;i++){const c=text[i];if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;}else if(c==='"')str=true;else if(c==="["||c==="{")depth++;else if((c==="]"||c==="}")&&--depth===0)return{raw:text.slice(start,i+1),value:JSON.parse(text.slice(start,i+1))};}throw Error("Unclosed constant");}
function buildController(base,scope,pins,H){
 const oldPrefix="research/checkpoints/actual196-next-eight-low-high-return-union139-native-preparation",prefix="research/checkpoints/actual196-next-six-low-high-return-union141-native-preparation",pair=["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming","P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction"],q=patcher(base);
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const ascii=s=>s.replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const descriptor=H(ascii(JSON.stringify(stable(scope.targets)))).sha256;
 q.replace(base.split("\n")[1],'"""Six remaining low/high return modules over literal139 plus the accepted Task51/high-family pair."""',"current docstring",1);
 q.replace(oldPrefix,prefix,"current packet prefix",1);
 for(const [name,value] of [["EXPECTED_MODULES",scope.targets.map(x=>x.module)],["EXPECTED_ENDPOINTS",scope.targets.flatMap(x=>x.endpoints)]])q.replace(jsonConstant(q.text,name).raw,JSON.stringify(value,null,1),name,1);
 q.replace("EXPECTED_OLD_MODULES=EXPECTED_UNION138_MODULES+EXPECTED_TASK33_MODULES",'EXPECTED_UNION139_MODULES=EXPECTED_UNION138_MODULES+EXPECTED_TASK33_MODULES\nEXPECTED_TASK51_HIGH_FAMILY_MODULES='+JSON.stringify(pair)+'\nEXPECTED_TASK51_HIGH_FAMILY_CASES=["run-52428315379"]\nEXPECTED_OLD_MODULES=EXPECTED_UNION139_MODULES+EXPECTED_TASK51_HIGH_FAMILY_MODULES',"accepted pair boundary",1);
 q.replace('TARGET_DESCRIPTOR_SHA="38ee412374f349838c921eff14d434f5ba2e6e406f9b03454777909700af9dfa"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"current target descriptor",1);
 q.replace("RECOVERY_INPUTS_READY=True","RECOVERY_INPUTS_READY=False","conditional preparation latch",1);
 q.replace("p196-next-eight-","p196-next-six-","current schemas");
 const replacements=[
 ['scope["new_module_count"]==8 and scope["new_endpoint_count"]==19','scope["new_module_count"]==6 and scope["new_endpoint_count"]==15'],
 ['scope["old_module_count"]==scope["provider_union_count"]==139 and scope["new_native_stages"]==24','scope["old_module_count"]==scope["provider_union_count"]==141 and scope["new_native_stages"]==18'],
 ['scope["portable_provider_ready_count"]==139','scope["portable_provider_ready_count"]==141'],
 ['scope["pending139_dependencies"]==[]','scope["pending139_dependencies"]==scope["pending141_dependencies"]==[]'],
 ['fixed eight-module scope','fixed six-module scope'],
 ['review["new_module_count"]==8 and review["new_endpoint_count"]==19','review["new_module_count"]==6 and review["new_endpoint_count"]==15'],
 ['review["old_module_count"]==139 and review["new_native_stages"]==24','review["old_module_count"]==141 and review["new_native_stages"]==18'],
 ['"complete_provider_union": "PROVIDER_UNION139.json"','"complete_provider_union": "PROVIDER_UNION141.json"'],
 ['project["old_module_count"]==139 and project["new_module_count"]==8','project["old_module_count"]==141 and project["new_module_count"]==6'],
 ['project["new_endpoint_count"]==19 and project["new_native_stages"]==24','project["new_endpoint_count"]==15 and project["new_native_stages"]==18'],
 ['full_inventory["new_module_count"]==8 and full_inventory["new_endpoint_count"]==19','full_inventory["new_module_count"]==6 and full_inventory["new_endpoint_count"]==15'],
 ['0<=index<len(EXPECTED_MODULES)==8','0<=index<len(EXPECTED_MODULES)==6'],
 ['union139["order"]==EXPECTED_OLD_MODULES','union139["order"]==EXPECTED_UNION139_MODULES'],
 ['len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_OLD_MODULES)','len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_UNION139_MODULES)'],
 ['len(dependencies)==139 and set(dependencies)==set(EXPECTED_OLD_MODULES)','len(dependencies)==141 and set(dependencies)==set(EXPECTED_OLD_MODULES)'],
 ['"provider_union_count":139','"provider_union_count":141'],
 ['"old_module_count":139','"old_module_count":141'],
 ['"source_object_files":278,"lake_trace_synthesized"','"source_object_files":282,"lake_trace_synthesized"'],
 ['"provider_union_sha256":digest(HERE/"PROVIDER_UNION139.json")','"provider_union_sha256":digest(HERE/"PROVIDER_UNION141.json")'],
 ['self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION139.json")','self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION141.json")'],
 ['self.bound["old_module_count"]==self.bound["provider_union_count"]==139 and len(self.bound["dependencies"])==139','self.bound["old_module_count"]==self.bound["provider_union_count"]==141 and len(self.bound["dependencies"])==141'],
 ['self.bound["source_object_files"]==278','self.bound["source_object_files"]==282'],
 ['final_union=json.loads((HERE/"PROVIDER_UNION139.json").read_text())','final_union=json.loads((HERE/"PROVIDER_UNION141.json").read_text())'],
 ['len(by_final)==139 and final_union["order"]==EXPECTED_OLD_MODULES','len(by_final)==141 and final_union["order"]==EXPECTED_OLD_MODULES'],
 ['len(self.receipts)==24 and len(self.accepted)==8','len(self.receipts)==18 and len(self.accepted)==6'],
 ['"endpoint_count":19,"explicit_imported_types":19','"endpoint_count":15,"explicit_imported_types":15'],
 ['"strict_compilations":8,"official_same_object_replays":8,"native_processes":24','"strict_compilations":6,"official_same_object_replays":6,"native_processes":18'],
 ['"old_source_object_files_unchanged":278','"old_source_object_files_unchanged":282']
 ];
 for(const [a,b] of replacements)q.replace(a,b,a);
 q.replace('    assert scope["received_task33_restoration_binding_pending"] is False, "BLOCKED: accepted Task33 receiving is incomplete"\n','    assert scope["received_task33_restoration_binding_pending"] is False, "BLOCKED: accepted Task33 receiving is incomplete"\n    assert scope["received_task51_high_family_restoration_binding_pending"] is False, "BLOCKED: accepted Task51/high-family receiving is incomplete"\n',"pair readiness guard",1);
 q.replace('    assert review["received_task33_ready"] is True\n','    assert review["received_task33_ready"] is True\n    assert review["base139_restoration_preserved"] is True\n    assert review["received_task51_high_family_ready"] is True\n    assert review["accepted_task51_high_family_import_only"] is True\n    assert review["task51_high_family_historical139_context_exact"] is True\n',"pair control requirements",1);
 q.replace('        "received_task33_context_subset": "TASK33_CONTEXT_SUBSET.json"\n','        "received_task33_context_subset": "TASK33_CONTEXT_SUBSET.json",\n        "base139_provider_union": "PROVIDER_UNION139.json",\n        "received_task51_high_family_restorer": "restore_received_task51_high_family.py",\n        "received_task51_high_family_restoration_plan": "EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json",\n        "received_task51_high_family_case_524283": "received-task51-high-family-groups/run-52428315379/CASE.json"\n',"pair role map",1);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const v=jsonConstant(q.text,name),drop=new Set(["sources/FourThirteenElevenOneIncoming.lean.txt","sources/ImportedAudit1.lean.txt","source-reviews/FourThirteenElevenOneIncoming/COMBINED_REVIEW.json","sources/FourteenTwoElevenReturnObstruction.lean.txt","sources/ImportedAudit2.lean.txt","source-reviews/FourteenTwoElevenReturnObstruction/COMBINED_REVIEW.json"]);
  const next=v.value.filter(x=>!drop.has(x)).concat(["PROVIDER_UNION141.json","restore_received_task51_high_family.py","EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json","received-task51-high-family-groups/run-52428315379/CASE.json"]);
  q.replace(v.raw,JSON.stringify(next,null,1),name+" six-only inventory",1);
 }
 const preflight=`    pair_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json").read_text())
    union141=json.loads((HERE/"PROVIDER_UNION141.json").read_text())
    assert pair_plan["schema"]=="p196-next-return-received-task51-high-family-restoration-plan-v1"
    assert pair_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert pair_plan["module_order"]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
    assert pair_plan["provider_count_before"]==139 and pair_plan["provider_count_after"]==141
    assert pair_plan["extra_provider_count"]==2
    assert pair_plan["source_object_files_before"]==278 and pair_plan["source_object_files_added"]==4 and pair_plan["source_object_files_after"]==282
    assert pair_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION139.json"]
    assert pair_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION141.json"]
    assert pair_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in pair_plan["groups"]]==EXPECTED_TASK51_HIGH_FAMILY_CASES
    assert len(pair_plan["groups"])==1 and pair_plan["groups"][0]["selected_member_count"]==17
    assert pair_plan["original_endpoint_requests"]==pair_plan["accepted_proof_replays"]==pair_plan["native_processes"]==pair_plan["ref_mutations"]==0
    assert pair_plan["canonical_keys_created"]==pair_plan["trace_files_created"]==0
    assert pair_plan["production_intake_performed_by_this_preparation"] is False
    assert scope["received_task51_high_family_descriptor"]==pair_plan["groups"][0]["descriptor_origin"]
    assert union141["provider_count"]==union141["ready_provider_count"]==141
    assert union141["source_object_files"]==union141["ready_source_object_files"]==282
    assert union141["historical_root_custody_admission_confirmed"] is True
    assert union141["providers"][:139]==union139["providers"]
    assert union141["order"]==EXPECTED_OLD_MODULES and union141["order"][139:]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
    by139={row["module"]:row for row in union139["providers"]}
    for group in pair_plan["groups"]:
        assert group["case_file"]=="received-task51-high-family-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
        pair_case=json.loads((HERE/relative(group["case_file"])).read_text())
        assert group["historical_context_provider_count"]==pair_case["original_old_module_count"]==139
        assert group["original"]==pair_case["original"] and group["original_partition"]==pair_case["original_partition"]
        assert [row["module"] for row in pair_case["providers"]]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
        assert pair_case["selected_member_count"]==group["selected_member_count"]==17
        assert pair_case["expected_old_objects"]=={m:{k:by139[m]["object"][k] for k in ("bytes","sha256")} for m in EXPECTED_UNION139_MODULES}
    provider_union=union141
`;
 q.replace('    assert set(EXPECTED_MODULES).isdisjoint(EXPECTED_OLD_MODULES)\n',preflight+'    assert set(EXPECTED_MODULES).isdisjoint(EXPECTED_OLD_MODULES)\n',"pair preflight",1);
 const donorStart=base.indexOf("    old138_snapshot=canonical_json(old)\n"),donorEnd=base.indexOf("    provider=provider_module()\n",donorStart);
 let prepare=base.slice(donorStart,donorEnd);
 const ids={old138_snapshot:"old139_snapshot",restoration138:"restoration139",EXPECTED_UNION138_MODULES:"EXPECTED_UNION139_MODULES",EXPECTED_TASK33_MODULES:"EXPECTED_TASK51_HIGH_FAMILY_MODULES",union138:"union139",union139:"union141",by139:"by141",t33_path:"pair_path",t33_spec:"pair_spec",t33_module:"pair_module",t33_result:"pair_result"};
 prepare=prepare.replace(/\b(old138_snapshot|restoration138|EXPECTED_UNION138_MODULES|EXPECTED_TASK33_MODULES|union138|union139|by139|t33_path|t33_spec|t33_module|t33_result)\b/g,x=>ids[x]);
 prepare=prepare.replace(/restore_received_task33/g,"restore_received_task51_high_family").replace(/r95_received_task33_restore/g,"r95_received_task51_high_family_restore").replace(/VERIFIED_RECEIVED_TASK33_DATA_ONLY/g,"VERIFIED_RECEIVED_TASK51_HIGH_FAMILY_DATA_ONLY").replace(/"received_task33"/g,'"received_task51_high_family"').replace(/PROVIDER_UNION139\.json/g,"PROVIDER_UNION141.json");
 prepare=prepare.replace(/"provider_count":138/g,'"provider_count":139').replace(/"source_object_files":276/g,'"source_object_files":278').replace(/\["base_provider_count"\]==138/g,'["base_provider_count"]==139').replace(/\["extra_provider_count"\]==1/g,'["extra_provider_count"]==2').replace(/\["provider_count"\]==139/g,'["provider_count"]==141').replace(/\["source_object_files"\]==2/g,'["source_object_files"]==4').replace(/\["selected_member_count"\]==10/g,'["selected_member_count"]==17').replace(/len\(by141\)==139/g,"len(by141)==141").replace(/\["providers"\]\[:138\]/g,'["providers"][:139]').replace(/len\(old\)==139 and len\(old\)\*2==278/g,"len(old)==141 and len(old)*2==282");
 q.replace('    assert len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_UNION139_MODULES)\n\n','    assert len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_UNION139_MODULES)\n\n'+prepare,"pair restore after139",1);
 const hashes=`            "history139_provider_union_sha256":digest(HERE/"PROVIDER_UNION139.json"),
            "received_task51_high_family_restorer_sha256":digest(HERE/"restore_received_task51_high_family.py"),
            "received_task51_high_family_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json"),
            "received_task51_high_family_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_RESULT.json"),
            "received_task51_high_family_case_sha256":{case:digest(HERE/"received-task51-high-family-groups"/case/"CASE.json") for case in EXPECTED_TASK51_HIGH_FAMILY_CASES},
`;
 q.replace('            "received_task33_context_subset_sha256":digest(HERE/"TASK33_CONTEXT_SUBSET.json"),\n','            "received_task33_context_subset_sha256":digest(HERE/"TASK33_CONTEXT_SUBSET.json"),\n'+hashes,"pair context digests",1);
 q.replace('"received_task33_provider_count":1,','"received_task33_provider_count":1,"received_task51_high_family_provider_count":2,',"pair count records",2);
 const init=`        assert self.bound["history139_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION139.json")
        assert self.bound["received_task51_high_family_provider_count"]==2
        assert self.bound["received_task51_high_family_restorer_sha256"]==digest(HERE/"restore_received_task51_high_family.py")
        assert self.bound["received_task51_high_family_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json")
        assert self.bound["received_task51_high_family_case_sha256"]=={case:digest(HERE/"received-task51-high-family-groups"/case/"CASE.json") for case in EXPECTED_TASK51_HIGH_FAMILY_CASES}
        pair_path=EVIDENCE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_RESULT.json"
        assert self.bound["received_task51_high_family_result_sha256"]==digest(pair_path)
        pair_result=json.loads(pair_path.read_text())
        assert pair_result["status"]=="VERIFIED_RECEIVED_TASK51_HIGH_FAMILY_DATA_ONLY"
        assert pair_result["base_provider_count"]==139 and pair_result["extra_provider_count"]==2
        assert pair_result["provider_count"]==141 and pair_result["source_object_files"]==4
        assert pair_result["selected_member_count"]==17
        assert pair_result["original_artifact_requests"]==pair_result["accepted_proof_processes"]==pair_result["native_processes"]==pair_result["ref_mutations"]==0
        assert pair_result["canonical_keys_created"]==pair_result["trace_files_created"]==0
        assert set(pair_result["providers"])==set(EXPECTED_TASK51_HIGH_FAMILY_MODULES)
`;
 q.replace('        final_union=json.loads((HERE/"PROVIDER_UNION141.json").read_text())\n',init+'        final_union=json.loads((HERE/"PROVIDER_UNION141.json").read_text())\n',"pair native verification",1);
 q.replace(',rf5_result,t33_result):',',rf5_result,t33_result,pair_result):',"pair result identity loop",1);
 if(pins)q.replace(jsonConstant(q.text,"INPUT_PINS").raw,JSON.stringify(pins,null,1),"complete99 current input pins",1);
 q.verify();
 return{controller:q.text,frames:q.frames,targetDescriptorSha:descriptor,controlFiles:jsonConstant(q.text,"CONTROL_FILES").value,executableFiles:jsonConstant(q.text,"EXECUTABLE_INPUT_FILES").value,inputPins:jsonConstant(q.text,"INPUT_PINS").value,newRestorationBlock:prepare};
}
module.exports={patcher,jsonConstant,buildController};
