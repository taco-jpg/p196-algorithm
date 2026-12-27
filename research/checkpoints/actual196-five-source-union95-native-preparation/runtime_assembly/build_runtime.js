function generateFive95Runtime(I,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const check=(ok,m)=>{if(!ok)throw Error(m);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 const files={...I.files},frames=[];let frameScope=null;
 const source=I.baseline_controller,reader=I.baseline_reader,workflow=I.baseline_workflow;
 const targets=JSON.parse(files["TARGETS.json"]).targets,names=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
 const accepted="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile";
 check(names.length===5&&endpoints.length===5&&!names.includes(accepted),"Fixed FIVE selection");
 check(I.prefix==="research/checkpoints/actual196-five-source-union95-native-preparation","Fixed current preparation path");
 function one(text,before,after,label,file){
   check(before!==after&&text.split(before).length===2,"Unique frame "+label);
   const out=text.replace(before,after);
   check(out.replace(after,before)===text,"Exact local inverse "+label);
   frames.push({file,callable:frameScope,label,before,after});return out;
 }
 function blocks(text){const m=[...text.matchAll(/^(?:def (\w+)\(|class (\w+):)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1]||x[2],text.slice(x.index,i+1<m.length?m[i+1].index:text.length)]));}
 const old=blocks(source),next={...old};
 check(Object.keys(old).length===28&&old.NativeGate,"Exact27 baseline functions plus NativeGate");
 frameScope="load_scope";let load=old.load_scope;
 load=one(load,'"p196-six-source-union94-fixed-scope-v1"','"p196-five-source-union95-fixed-scope-v1"',"scope schema","controller");
 load=one(load,'scope["new_module_count"]==6 and scope["new_endpoint_count"]==6','scope["new_module_count"]==5 and scope["new_endpoint_count"]==5',"five full endpoints","controller");
 load=one(load,'scope["old_module_count"]==scope["provider_union_count"]==94 and scope["new_native_stages"]==18','scope["old_module_count"]==scope["provider_union_count"]==95 and scope["new_native_stages"]==15',"95 providers and15 stages","controller");
 load=one(load,'    assert scope["receiver_original_requests_in_this_gate"]==0 and scope["receiving_binding_required"] is True\n','    assert scope["receiver_original_requests_in_this_gate"]==0 and scope["receiving_binding_required"] is True\n    assert scope["extra3_restoration_binding_pending"] is False and scope["extra1_restoration_binding_pending"] is False\n',"actual received provider readiness","controller");
 load=one(load,'"BLOCKED: fixed SIX scope is not frozen"','"BLOCKED: fixed FIVE95 scope is not frozen"',"scope diagnostic","controller");
 next.load_scope=load;
 frameScope="bind_control_review";let bind=old.bind_control_review;
 bind=one(bind,'"p196-six-source-union94-control-review-v1"','"p196-five-source-union95-control-review-v1"',"current control schema","controller");
 bind=one(bind,'review["new_module_count"]==6 and review["new_endpoint_count"]==6','review["new_module_count"]==5 and review["new_endpoint_count"]==5',"control5/full5","controller");
 bind=one(bind,'review["old_module_count"]==94 and review["new_native_stages"]==18','review["old_module_count"]==95 and review["new_native_stages"]==15',"control95/15","controller");
 bind=one(bind,'    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True\n','    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True\n    assert review["base94_restoration_preserved"] is True and review["received_git1_ready"] is True\n    assert review["literal_received_validator_preserved"] is True and review["accepted174_excluded_from_new_targets"] is True\n',"current git1 controls","controller");
 bind=one(bind,'"controller": "prepare_six_union94_gate.py"','"controller": "prepare_five_union95_gate.py"',"current controller role","controller");
 bind=one(bind,'"workflow": "research-serotine95-six-source-union94.yml.txt"','"workflow": "research-serotine95-five-source-union95.yml.txt"',"current workflow role","controller");
 bind=one(bind,'"complete_provider_union": "PROVIDER_UNION94.json"','"complete_provider_union": "PROVIDER_UNION95.json",\n        "previous_provider_union": "PROVIDER_UNION94.json",\n        "received_git1_restorer": "restore_received_git1.py",\n        "received_git1_restoration_plan": "EXTRA_RECEIVED_GIT1_PLAN.json",\n        "received_original_validator": "validate_received_originals.py",\n        "received174_original_case": "RECEIVED174_ORIGINAL_CASE.json"',"five additional current roles","controller");
 next.bind_control_review=bind;
 frameScope="preflight";let pre=old.preflight;
 pre=one(pre,'"research-serotine95-six-source-union94.yml"','"research-serotine95-five-source-union95.yml"',"only current workflow allowlist","controller");
 pre=one(pre,'"research-serotine95-six-source-union94.yml.txt"','"research-serotine95-five-source-union95.yml.txt"',"current reviewed workflow bytes","controller");
 pre=one(pre,'"p196-six-source-union94-project-closure-v1"','"p196-five-source-union95-project-closure-v1"',"current project schema","controller");
 pre=one(pre,'project["old_module_count"]==94 and project["new_module_count"]==6','project["old_module_count"]==95 and project["new_module_count"]==5',"project95/5","controller");
 pre=one(pre,'project["new_endpoint_count"]==6 and project["new_native_stages"]==18','project["new_endpoint_count"]==5 and project["new_native_stages"]==15',"project full5/15","controller");
 const oldUnionBlock=String.raw`    provider_union=json.loads((HERE/"PROVIDER_UNION94.json").read_text())
    base_union=json.loads((HERE/"PROVIDER_UNION.json").read_text())
    assert base_union["provider_count"]==91 and base_union["order"]==EXPECTED_BASE_MODULES
    assert provider_union["provider_count"]==94 and provider_union["order"][91:]==EXPECTED_EXTRA_MODULES
    assert provider_union["providers"][:91]==base_union["providers"]
    extra_plan=json.loads((HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json").read_text())
    assert extra_plan["schema"]=="p196-six-received-git3-restoration-plan-v1"
    assert [p["module"] for p in extra_plan["providers"]]==EXPECTED_EXTRA_MODULES
    assert extra_plan["provider_count_before"]==91 and extra_plan["provider_count_after"]==94
    assert extra_plan["original_endpoint_requests"]==extra_plan["accepted_proof_replays"]==0
`;
 const newUnionBlock=String.raw`    provider_union=json.loads((HERE/"PROVIDER_UNION95.json").read_text())
    previous_union=json.loads((HERE/"PROVIDER_UNION94.json").read_text())
    base_union=json.loads((HERE/"PROVIDER_UNION.json").read_text())
    assert base_union["provider_count"]==91 and base_union["order"]==EXPECTED_BASE_MODULES
    assert previous_union["provider_count"]==94 and previous_union["order"][91:]==EXPECTED_EXTRA_MODULES
    assert previous_union["providers"][:91]==base_union["providers"]
    extra_plan=json.loads((HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json").read_text())
    assert extra_plan["schema"]=="p196-six-received-git3-restoration-plan-v1"
    assert [p["module"] for p in extra_plan["providers"]]==EXPECTED_EXTRA_MODULES
    assert extra_plan["provider_count_before"]==91 and extra_plan["provider_count_after"]==94
    assert extra_plan["original_endpoint_requests"]==extra_plan["accepted_proof_replays"]==0
    assert previous_union["order"]==EXPECTED_PREVIOUS_MODULES
    assert provider_union["provider_count"]==95 and provider_union["source_object_files"]==190
    assert provider_union["providers"][:94]==previous_union["providers"]
    assert provider_union["order"][:94]==EXPECTED_PREVIOUS_MODULES
    assert provider_union["order"][94:]==EXPECTED_RECEIVED_ONE_MODULES
    received_plan=json.loads((HERE/"EXTRA_RECEIVED_GIT1_PLAN.json").read_text())
    assert received_plan["schema"]=="p196-five-received-git1-restoration-plan-v1"
    assert received_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert received_plan["module_order"]==EXPECTED_RECEIVED_ONE_MODULES
    assert received_plan["provider_count_before"]==94 and received_plan["provider_count_after"]==95
    assert received_plan["source_object_files_before"]==188 and received_plan["source_object_files_after"]==190
    assert received_plan["original_endpoint_requests"]==received_plan["accepted_proof_replays"]==received_plan["native_processes"]==0
    assert received_plan["canonical_keys_created"]==received_plan["trace_files_created"]==0
    assert received_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION94.json")
    assert received_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert received_plan["case_pin"]["sha256"]==digest(HERE/"RECEIVED174_ORIGINAL_CASE.json")
    assert set(EXPECTED_MODULES).isdisjoint(EXPECTED_RECEIVED_ONE_MODULES)
`;
 pre=one(pre,oldUnionBlock,newUnionBlock,"preserve94 then require exact received174 union","controller");
 pre=one(pre,'"p196-six-source-review-schema-allowlist-v1"','"p196-five95-source-review-schema-allowlist-v1"',"current source review schema document","controller");
 pre=one(pre,'schemas["allowed"]==["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"]','schemas["allowed"]==["p196-independent-source-api-review-v1"]',"only selected five review schemas","controller");
 pre=one(pre,'"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,','"provider_union_count":95,"base_provider_union_count":91,"existing_git_provider_count":3,"received_git1_provider_count":1,',"preflight current counts","controller");
 pre=one(pre,'0<=index<len(EXPECTED_MODULES)==6','0<=index<len(EXPECTED_MODULES)==5',"five current source-review indexes","controller");
 next.preflight=pre;
 frameScope="prepare";let prepare=old.prepare;
 prepare=one(prepare,'len(by_module)==94 and set(by_module)==set(EXPECTED_OLD_MODULES)','len(by_module)==94 and set(by_module)==set(EXPECTED_PREVIOUS_MODULES)',"literal old94 set before extension","controller");
 prepare=one(prepare,'len(old)==94 and set(old)==set(EXPECTED_OLD_MODULES)','len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)',"preserved94 completion","controller");
 const beforeInsert='    assert len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)\n    provider=provider_module()\n';
 const receivedInsert=String.raw`    assert len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)
    previous_old=canonical_json(old)
    restoration94={"status":"VERIFIED","provider_count":94,"source_object_files":188,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"]} for m in EXPECTED_PREVIOUS_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    received_path=HERE/"restore_received_git1.py"
    check(received_path,INPUT_PINS["restore_received_git1.py"]["sha256"],INPUT_PINS["restore_received_git1.py"]["bytes"])
    received_spec=importlib.util.spec_from_file_location("r95_received_git1_restore",received_path)
    restore_received_git1=importlib.util.module_from_spec(received_spec)
    received_spec.loader.exec_module(restore_received_git1)
    received_result=restore_received_git1.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)
    assert received_result["status"]=="VERIFIED_RECEIVED_GIT1_DATA_ONLY"
    assert received_result["base_provider_count"]==94 and received_result["extra_provider_count"]==1
    assert received_result["provider_count"]==95 and received_result["source_object_files"]==2
    assert received_result["original_artifact_requests"]==received_result["accepted_proof_processes"]==received_result["native_processes"]==received_result["ref_mutations"]==0
    assert received_result["canonical_keys_created"]==received_result["trace_files_created"]==0
    assert list(received_result["providers"])==EXPECTED_RECEIVED_ONE_MODULES
    union95=json.loads((HERE/"PROVIDER_UNION95.json").read_text())
    assert union95["providers"][:94]==union94["providers"]
    assert union95["order"]==EXPECTED_OLD_MODULES
    received_by_module={row["module"]:row for row in union95["providers"]}
    assert len(received_by_module)==95 and set(received_by_module)==set(EXPECTED_OLD_MODULES)
    for module in EXPECTED_RECEIVED_ONE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=received_result["providers"][module]
        row=received_by_module[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]=="received_git1"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_PREVIOUS_MODULES})==previous_old
    assert len(old)==95 and set(old)==set(EXPECTED_OLD_MODULES)
    provider=provider_module()
`;
 prepare=one(prepare,beforeInsert,receivedInsert,"append one received provider after literal94 restoration","controller");
 prepare=one(prepare,'len(dependencies)==94 and set(dependencies)==set(EXPECTED_OLD_MODULES)','len(dependencies)==95 and set(dependencies)==set(EXPECTED_OLD_MODULES)',"complete95 actual dependency files","controller");
 prepare=one(prepare,'"provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),','"provider_union_sha256":digest(HERE/"PROVIDER_UNION95.json"),\n            "previous_provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),\n            "received_git1_restorer_sha256":digest(HERE/"restore_received_git1.py"),\n            "received_original_validator_sha256":digest(HERE/"validate_received_originals.py"),\n            "received174_case_sha256":digest(HERE/"RECEIVED174_ORIGINAL_CASE.json"),\n            "received_git1_plan_sha256":digest(HERE/"EXTRA_RECEIVED_GIT1_PLAN.json"),\n            "received_git1_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT1_RESULT.json"),',"current context binds exact1 and original94 inputs","controller");
 prepare=one(prepare,'"old_module_count":94,"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,','"old_module_count":95,"provider_union_count":95,"base_provider_union_count":91,"existing_git_provider_count":3,"received_git1_provider_count":1,',"context95 counts","controller");
 prepare=one(prepare,'"source_object_files":188,"lake_trace_synthesized":False,"ledger_written":False','"source_object_files":190,"lake_trace_synthesized":False,"ledger_written":False',"context190 files","controller");
 next.prepare=prepare;

 frameScope="NativeGate";let gate=old.NativeGate;
 gate=one(gate,'self.bound["old_module_count"]==self.bound["provider_union_count"]==94 and len(self.bound["dependencies"])==94',
   'self.bound["old_module_count"]==self.bound["provider_union_count"]==95 and len(self.bound["dependencies"])==95',
   "native context complete95 membership","controller");
 gate=one(gate,'self.bound["source_object_files"]==188 and self.bound["receiver_original_requests"]==0',
   'self.bound["source_object_files"]==190 and self.bound["receiver_original_requests"]==0',
   "native context190 original files","controller");
 gate=one(gate,'        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")\n',
   '        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION95.json")\n'+
   '        assert self.bound["previous_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")\n'+
   '        assert self.bound["received_git1_provider_count"]==1\n'+
   '        assert self.bound["received_git1_restorer_sha256"]==digest(HERE/"restore_received_git1.py")\n'+
   '        assert self.bound["received_original_validator_sha256"]==digest(HERE/"validate_received_originals.py")\n'+
   '        assert self.bound["received174_case_sha256"]==digest(HERE/"RECEIVED174_ORIGINAL_CASE.json")\n'+
   '        assert self.bound["received_git1_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_GIT1_PLAN.json")\n',
   "native binds complete95 and literal94 received1 controls","controller");
 const beforeResults='        for result in (restored_result,extra_result):\n';
 const afterResults=[
 '        received_path=EVIDENCE/"EXTRA_RECEIVED_GIT1_RESULT.json"',
 '        assert self.bound["received_git1_result_sha256"]==digest(received_path)',
 '        received_result=json.loads(received_path.read_text())',
 '        assert received_result["status"]=="VERIFIED_RECEIVED_GIT1_DATA_ONLY"',
 '        assert received_result["base_provider_count"]==94 and received_result["extra_provider_count"]==1',
 '        assert received_result["provider_count"]==95 and received_result["source_object_files"]==2',
 '        assert received_result["original_artifact_requests"]==received_result["accepted_proof_processes"]==received_result["native_processes"]==received_result["ref_mutations"]==0',
 '        assert received_result["canonical_keys_created"]==received_result["trace_files_created"]==0',
 '        assert set(received_result["providers"])==set(EXPECTED_RECEIVED_ONE_MODULES)',
 '        for result in (restored_result,extra_result,received_result):'
 ].join("\n")+"\n";
 gate=one(gate,beforeResults,afterResults,"native requires actual git1 result and all95 pair bindings","controller");
 gate=one(gate,'len(self.receipts)==18 and len(self.accepted)==6','len(self.receipts)==15 and len(self.accepted)==5',
   "native exact15 stages and5 accepted targets","controller");
 gate=one(gate,'"modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6,',
   '"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5,',"native full5 output cardinality","controller");
 gate=one(gate,'"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,',
   '"strict_compilations":5,"official_same_object_replays":5,"native_processes":15,',"native5 strict pipelines","controller");
 gate=one(gate,'"old_source_object_files_unchanged":188,"old_module_builds":0,"old_module_replays":0,',
   '"old_source_object_files_unchanged":190,"old_module_builds":0,"old_module_replays":0,',"native preserves all95 original pairs","controller");
 next.NativeGate=gate;

 frameScope=null;let controller=source;
 for(const name of ["load_scope","bind_control_review","preflight","prepare","NativeGate"]){
   check(controller.split(old[name]).length===2,"Unique whole callable "+name);
   controller=controller.replace(old[name],next[name]);
 }
 function replaceJsonGlobal(text,name,value,file){
   const re=new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\})\\n","m");
   const m=text.match(re);check(!!m,"JSON global "+name);
   return one(text,m[0],name+"="+JSON.stringify(value,null,1)+"\n","global "+name,file);
 }
 let currentReader=one(reader,
   'CACHE_PREFIX = "research/checkpoints/actual196-six-source-union94-native-preparation/origin-cache"',
   'CACHE_PREFIX = '+JSON.stringify(I.prefix+"/origin-cache"),"cache routing","reader");
 const manifest=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 const entries=manifest.entries;
 check(Array.isArray(entries),"Complete cache address array");
 const counts=[entries.length,Object.keys(manifest.original_api_commits).length,entries.filter(e=>e.content_kind==="opaque_binary").length];
 check(eq(counts,I.cache_counts),"Computed complete cache cardinalities");
 currentReader=one(currentReader,"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 180, 30, 17",
   "ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = "+counts.join(", "),"exact cache cardinalities","reader");
 check(currentReader.slice(currentReader.indexOf("\ndef "))===reader.slice(reader.indexOf("\ndef ")),"All reader callable bodies literal");
 check(currentReader.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"'),"Derived preparation prefix guard retained");
 files["git_origin_cache.py"]=currentReader;
 controller=one(controller,
   '"""Inactive six new modules with 94 verified import-only providers; no accepted proof replay."""',
   '"""Inactive five new modules with 95 verified import-only providers; no accepted proof replay."""',
   "fixed gate description","controller");
 controller=one(controller,'SOURCE_PACKET="research/checkpoints/actual196-six-source-union94-native-preparation"',
   'SOURCE_PACKET='+JSON.stringify(I.prefix),"current source packet","controller");
 controller=one(controller,'WORKFLOW=".github/workflows/research-serotine95-six-source-union94.yml"',
   'WORKFLOW=".github/workflows/research-serotine95-five-source-union95.yml"',"current workflow route","controller");
 controller=replaceJsonGlobal(controller,"EXPECTED_MODULES",names,"controller");
 controller=replaceJsonGlobal(controller,"EXPECTED_ENDPOINTS",endpoints,"controller");
 controller=one(controller,"EXPECTED_OLD_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES",
   "EXPECTED_PREVIOUS_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES\n"+
   "EXPECTED_RECEIVED_ONE_MODULES="+JSON.stringify([accepted])+"\n"+
   "EXPECTED_OLD_MODULES=EXPECTED_PREVIOUS_MODULES+EXPECTED_RECEIVED_ONE_MODULES",
   "literal previous94 plus received174","controller");
 const descriptor=H(stable(targets)).sha256;
 controller=one(controller,'TARGET_DESCRIPTOR_SHA="4331002752342728f539b59e2433c46ceeee621ad7f231afb30ae392c15399bc"',
   "TARGET_DESCRIPTOR_SHA="+JSON.stringify(descriptor),"current target descriptor","controller");
 if(!I.received_ready)controller=one(controller,"RECOVERY_INPUTS_READY=True","RECOVERY_INPUTS_READY=False","unarmed pending received174 boundary","controller");
 const baselinePinsMatch=source.match(/^INPUT_PINS=(\{[\s\S]*?\n\})\n/m);
 check(!!baselinePinsMatch,"Baseline complete input pins");
 const pinNames=Object.keys(JSON.parse(baselinePinsMatch[1])).concat([
   "PROVIDER_UNION95.json","restore_received_git1.py","EXTRA_RECEIVED_GIT1_PLAN.json",
   "validate_received_originals.py","RECEIVED174_ORIGINAL_CASE.json"]);
 const inputPins={};
 for(const name of pinNames){check(typeof files[name]==="string","Complete current input "+name);inputPins[name]=H(files[name]);}
 controller=replaceJsonGlobal(controller,"INPUT_PINS",inputPins,"controller");
 function currentList(name){
   const m=source.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])\\n","m"));
   check(!!m,"Original file list "+name);
   const oldList=JSON.parse(m[1]),out=oldList.filter(x=>x!=="reviews/TenSeventeenFourIncomingProfile.COMBINED_REVIEW.json")
     .map(x=>x==="prepare_six_union94_gate.py"?"prepare_five_union95_gate.py":
       x==="research-serotine95-six-source-union94.yml.txt"?"research-serotine95-five-source-union95.yml.txt":x);
   for(const x of ["PROVIDER_UNION95.json","restore_received_git1.py","EXTRA_RECEIVED_GIT1_PLAN.json",
       "validate_received_originals.py","RECEIVED174_ORIGINAL_CASE.json"])out.push(x);
   check(new Set(out).size===out.length,"Unique current file list "+name);
   return out;
 }
 const controlFiles=currentList("CONTROL_FILES"),executableInputs=currentList("EXECUTABLE_INPUT_FILES");
 controller=replaceJsonGlobal(controller,"CONTROL_FILES",controlFiles,"controller");
 controller=replaceJsonGlobal(controller,"EXECUTABLE_INPUT_FILES",executableInputs,"controller");
 let currentWorkflow=workflow;
 const workflowRules=[
   ["Verify six exterior modules against 94 restored accepted providers","Verify five remaining source modules against 95 restored accepted providers"],
   ["p196-serotine95-six-source-union94","p196-serotine95-five-source-union95"],
   ["Check six reviewed modules, six endpoints and 94 accepted providers","Check five reviewed modules, five endpoints and 95 accepted providers"],
   ["research/checkpoints/actual196-six-source-union94-native-preparation",I.prefix],
   ["prepare_six_union94_gate.py","prepare_five_union95_gate.py"],
   ["Restore the verified 91-provider base, three accepted Git members and original official runtime",
     "Restore the exact94-provider base, one received accepted provider and original official runtime"],
   ["Six strict compiles, official same-object replays and six full-type imported audits",
     "Five strict compiles, official same-object replays and five full-type imported audits"]
 ];
 for(const [before,after]of workflowRules){check(currentWorkflow.includes(before),"Workflow frame "+before);currentWorkflow=currentWorkflow.split(before).join(after);}
 const syntaxOld=I.prefix+"/restore_received_git3.py\n";
 check(currentWorkflow.split(syntaxOld).length===2,"One syntax-check line");
 currentWorkflow=currentWorkflow.replace(syntaxOld,I.prefix+"/restore_received_git3.py "+I.prefix+"/restore_received_git1.py "+I.prefix+"/validate_received_originals.py\n");
 frames.push({file:"workflow",label:"fixed FIVE95 routing, counts and syntax inputs",before:workflow,after:currentWorkflow,rules:workflowRules});
 files["prepare_five_union95_gate.py"]=controller;
 files["research-serotine95-five-source-union95.yml.txt"]=currentWorkflow;
 const now=blocks(controller),functionBindings=[];
 for(const [name,before]of Object.entries(old)){
   check(typeof now[name]==="string","Current callable "+name);
   const changed=before!==now[name];
   check(changed===["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(name),"Exact changed callable set "+name);
   functionBindings.push({name,changed,before:H(before),after:H(now[name]),literal_unchanged:!changed});
 }
 check(Object.keys(now).length===28,"27 complete current functions plus NativeGate");
 check(now.execute===old.execute&&now.native_limits===old.native_limits&&now.child_limits===old.child_limits&&now.collect===old.collect,"Official strict stage/resources/collection unchanged");
 for(const [file,current,before]of [["controller",controller,source],["reader",currentReader,reader],["workflow",currentWorkflow,workflow]]){
   let inverse=current;
   for(const f of frames.filter(x=>x.file===file&&!x.callable).reverse()){
     check(inverse.split(f.after).length===2,"Unique complete inverse "+f.label);
     inverse=inverse.replace(f.after,f.before);
   }
   if(file==="controller"){
     for(const name of ["load_scope","bind_control_review","preflight","prepare","NativeGate"]){
       const currentBlock=blocks(inverse)[name];let restored=currentBlock;
       for(const f of frames.filter(x=>x.file==="controller"&&x.callable===name).reverse()){
         check(restored.split(f.after).length===2,"Unique scoped inverse "+name+"/"+f.label);
         restored=restored.replace(f.after,f.before);
       }
       check(restored===old[name],"Whole callable inverse "+name);
       check(inverse.split(currentBlock).length===2,"Whole inverse callable location "+name);
       inverse=inverse.replace(currentBlock,restored);
     }
   }
   check(inverse===before,"Complete exact file inverse "+file);
 }

 function methods(text){const m=[...text.matchAll(/^    def (\w+)\(/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],text.slice(x.index,i+1<m.length?m[i+1].index:text.length)]));}
 const oldMethods=methods(old.NativeGate),newMethods=methods(now.NativeGate),methodBindings=[];
 check(Object.keys(oldMethods).length===7&&eq(Object.keys(oldMethods),Object.keys(newMethods)),"Seven current NativeGate methods");
 for(const [name,before]of Object.entries(oldMethods)){
   const changed=before!==newMethods[name];
   check(changed===["__init__","execute"].includes(name),"Exact class method delta "+name);
   methodBindings.push({name,changed,before:H(before),after:H(newMethods[name]),literal_unchanged:!changed});
 }
 check(newMethods.stage===oldMethods.stage,"Every strict compile/replay/audit stage byte unchanged");
 const roles=Object.fromEntries([...now.bind_control_review.matchAll(/^\s*"([a-z0-9_]+)": "([^"]+)"/gm)].map(m=>[m[1],m[2]]));
 check(Object.keys(roles).length===29,"29 concrete control roles");
 return {schema:"p196-five95-generated-runtime-v1",received_ready:I.received_ready,
   files,frames,function_bindings:functionBindings,method_bindings:methodBindings,roles,input_pins:inputPins,
   control_files:controlFiles,executable_input_files:executableInputs,
   target_descriptor_sha256:descriptor,cache_counts:counts,
   scope:{new_module_count:5,new_endpoint_count:5,new_native_stages:15,old_module_count:95,source_object_files:190,project_node_count:100},
   qualification:"Source-only generated runtime. No Python, Lean, native stage, original endpoint, ref mutation or opaque payload acquisition is performed by this generator."};
}
