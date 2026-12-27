function generateFive104Runtime(I,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const check=(ok,m)=>{if(!ok)throw Error(m);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 const files={...I.files},frames=[];let frameScope=null;
 const source=I.baseline_controller,reader=I.baseline_reader,workflow=I.baseline_workflow;
 const targets=JSON.parse(files["scope.json"]).targets,names=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
 const existingPlan=JSON.parse(files["EXTRA_EXISTING_GIT4_PLAN.json"]),receivedPlan=JSON.parse(files["EXTRA_RECEIVED_GIT6_PLAN.json"]);
 check(names.length===5&&endpoints.length===8,"Fixed FIVE104 selection");
 check(I.prefix==="research/checkpoints/actual196-five-composition-union104-native-preparation","Fixed current preparation path");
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
 load=one(load,'"p196-six-source-union94-fixed-scope-v1"','"p196-five-composition-union104-fixed-scope-v1"',"scope schema","controller");
 load=one(load,'scope["new_module_count"]==6 and scope["new_endpoint_count"]==6','scope["new_module_count"]==5 and scope["new_endpoint_count"]==8',"five modules eight full endpoints","controller");
 load=one(load,'scope["old_module_count"]==scope["provider_union_count"]==94 and scope["new_native_stages"]==18','scope["old_module_count"]==scope["provider_union_count"]==104 and scope["new_native_stages"]==15',"104 providers and15 stages","controller");
 load=one(load,'    assert scope["receiver_original_requests_in_this_gate"]==0 and scope["receiving_binding_required"] is True\n','    assert scope["receiver_original_requests_in_this_gate"]==0 and scope["receiving_binding_required"] is True\n    assert scope["extra3_restoration_binding_pending"] is False\n    assert scope["existing4_restoration_binding_pending"] is False and scope["received6_restoration_binding_pending"] is False\n    assert scope["portable_provider_ready_count"]==104\n',"all104 transport readiness","controller");
 load=one(load,'"BLOCKED: fixed SIX scope is not frozen"','"BLOCKED: fixed FIVE104 scope is not frozen"',"scope diagnostic","controller");
 next.load_scope=load;
 frameScope="bind_control_review";let bind=old.bind_control_review;
 bind=one(bind,'"p196-six-source-union94-control-review-v1"','"p196-five-composition-union104-control-review-v1"',"current control schema","controller");
 bind=one(bind,'review["new_module_count"]==6 and review["new_endpoint_count"]==6','review["new_module_count"]==5 and review["new_endpoint_count"]==8',"control5/full8","controller");
 bind=one(bind,'review["old_module_count"]==94 and review["new_native_stages"]==18','review["old_module_count"]==104 and review["new_native_stages"]==15',"control104/15","controller");
 bind=one(bind,'    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True\n','    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True\n    assert review["base94_restoration_preserved"] is True and review["existing_git4_ready"] is True and review["received_git6_ready"] is True\n    assert review["literal_received_validator_preserved"] is True and review["historical_contexts_preserved"] is True\n    assert review["selected_direct_dependencies_exact"] is True and review["source_review_git_aliases_strict"] is True\n',"current extra10 controls","controller");
 bind=one(bind,'"controller": "prepare_six_union94_gate.py"','"controller": "prepare_five_union104_gate.py"',"current controller role","controller");
 bind=one(bind,'"workflow": "research-serotine95-six-source-union94.yml.txt"','"workflow": "research-serotine95-five-composition-union104.yml.txt"',"current workflow role","controller");
 bind=one(bind,'"complete_provider_union": "PROVIDER_UNION94.json"','"complete_provider_union": "PROVIDER_UNION104.json",\n        "previous_provider_union": "PROVIDER_UNION94.json",\n        "intermediate_provider_union": "PROVIDER_UNION98.json",\n        "existing_git4_restorer": "restore_existing_git4.py",\n        "existing_git4_restoration_plan": "EXTRA_EXISTING_GIT4_PLAN.json",\n        "received_git6_restorer": "restore_received_git6.py",\n        "received_git6_restoration_plan": "EXTRA_RECEIVED_GIT6_PLAN.json",\n        "received_original_validator": "validate_received_originals.py",\n        "received_case_519782": "received-groups/run-51978201218/CASE.json",\n        "received_case_519653": "received-groups/run-51965385590/CASE.json",\n        "received_case_521199": "received-groups/run-52119975011/CASE.json"',"ten added current roles","controller");
 next.bind_control_review=bind;
 frameScope="preflight";let pre=old.preflight;
 pre=one(pre,'"research-serotine95-six-source-union94.yml"','"research-serotine95-five-composition-union104.yml"',"only current workflow allowlist","controller");
 pre=one(pre,'"research-serotine95-six-source-union94.yml.txt"','"research-serotine95-five-composition-union104.yml.txt"',"current reviewed workflow bytes","controller");
 pre=one(pre,'"p196-six-source-union94-project-closure-v1"','"p196-five-composition-union104-project-closure-v1"',"current project schema","controller");
 pre=one(pre,'project["old_module_count"]==94 and project["new_module_count"]==6','project["old_module_count"]==104 and project["new_module_count"]==5',"project104/5","controller");
 pre=one(pre,'project["new_endpoint_count"]==6 and project["new_native_stages"]==18','project["new_endpoint_count"]==8 and project["new_native_stages"]==15',"project full8/15","controller");
 const oldUnionBlock=I.original_union_preflight_frame;
 check(oldUnionBlock===old.preflight.slice(old.preflight.indexOf('    provider_union=json.loads'),old.preflight.indexOf('    assert provider_union["order"]==EXPECTED_OLD_MODULES')),"Exact original94 preflight frame");
 pre=one(pre,oldUnionBlock,I.current_union_preflight_frame,"literal94 plus current4 and6 union contracts","controller");
 pre=one(pre,'"p196-six-source-review-schema-allowlist-v1"','"p196-five104-source-review-schema-allowlist-v1"',"current source review schema document","controller");
 pre=one(pre,'schemas["allowed"]==["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"]','schemas["allowed"]==["p196-independent-source-api-review-v1"]',"only selected genuine source schemas","controller");
 pre=one(pre,'"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,','"provider_union_count":104,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,',"preflight current counts","controller");
 pre=one(pre,'0<=index<len(EXPECTED_MODULES)==6','0<=index<len(EXPECTED_MODULES)==5',"five current source-review indexes","controller");
 pre=one(pre,'            assert entry["git_blob_sha1"]==target[role+"_git_blob"]\n','            aliases=[entry[key] for key in ("git_blob","git_blob_sha1") if key in entry]\n            assert aliases and all(value==target[role+"_git_blob"] for value in aliases)\n',"strict declared Git-pin alias compatibility","controller");
 next.preflight=pre;

 frameScope="prepare";let prepare=old.prepare;
 prepare=one(prepare,'len(by_module)==94 and set(by_module)==set(EXPECTED_OLD_MODULES)','len(by_module)==94 and set(by_module)==set(EXPECTED_PREVIOUS_MODULES)',"literal94 set before extension","controller");
 prepare=one(prepare,'len(old)==94 and set(old)==set(EXPECTED_OLD_MODULES)','len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)',"preserved94 completion","controller");
 prepare=one(prepare,'    assert len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)\n    provider=provider_module()\n',I.restore_extension_frame,"append exact4 then exact6 after literal94","controller");
 prepare=one(prepare,'len(dependencies)==94 and set(dependencies)==set(EXPECTED_OLD_MODULES)','len(dependencies)==104 and set(dependencies)==set(EXPECTED_OLD_MODULES)',"complete104 dependency files","controller");
 prepare=one(prepare,'"provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),',
   '"provider_union_sha256":digest(HERE/"PROVIDER_UNION104.json"),\n'+
   '            "previous_provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),\n'+
   '            "intermediate_provider_union_sha256":digest(HERE/"PROVIDER_UNION98.json"),\n'+
   '            "existing_git4_restorer_sha256":digest(HERE/"restore_existing_git4.py"),\n'+
   '            "existing_git4_plan_sha256":digest(HERE/"EXTRA_EXISTING_GIT4_PLAN.json"),\n'+
   '            "existing_git4_result_sha256":digest(EVIDENCE/"EXTRA_EXISTING_GIT4_RESULT.json"),\n'+
   '            "received_git6_restorer_sha256":digest(HERE/"restore_received_git6.py"),\n'+
   '            "received_git6_plan_sha256":digest(HERE/"EXTRA_RECEIVED_GIT6_PLAN.json"),\n'+
   '            "received_git6_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT6_RESULT.json"),\n'+
   '            "received_original_validator_sha256":digest(HERE/"validate_received_originals.py"),\n'+
   '            "received_case_sha256":{case:digest(HERE/"received-groups"/case/"CASE.json") for case in EXPECTED_RECEIVED_CASES},',
   "current context binds exact10 and literal94 inputs","controller");
 prepare=one(prepare,'"old_module_count":94,"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,',
   '"old_module_count":104,"provider_union_count":104,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,',
   "context104 counts","controller");
 prepare=one(prepare,'"source_object_files":188,"lake_trace_synthesized":False,"ledger_written":False','"source_object_files":208,"lake_trace_synthesized":False,"ledger_written":False',"context208 files","controller");
 next.prepare=prepare;

 frameScope="NativeGate";let gate=old.NativeGate;
 gate=one(gate,'self.bound["old_module_count"]==self.bound["provider_union_count"]==94 and len(self.bound["dependencies"])==94','self.bound["old_module_count"]==self.bound["provider_union_count"]==104 and len(self.bound["dependencies"])==104',"native complete104 membership","controller");
 gate=one(gate,'self.bound["source_object_files"]==188 and self.bound["receiver_original_requests"]==0','self.bound["source_object_files"]==208 and self.bound["receiver_original_requests"]==0',"native208 original files","controller");
 gate=one(gate,'        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")\n',
   '        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION104.json")\n'+
   '        assert self.bound["previous_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")\n'+
   '        assert self.bound["intermediate_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION98.json")\n'+
   '        assert self.bound["existing_git4_provider_count"]==4 and self.bound["received_git6_provider_count"]==6\n'+
   '        assert self.bound["existing_git4_restorer_sha256"]==digest(HERE/"restore_existing_git4.py")\n'+
   '        assert self.bound["existing_git4_plan_sha256"]==digest(HERE/"EXTRA_EXISTING_GIT4_PLAN.json")\n'+
   '        assert self.bound["received_git6_restorer_sha256"]==digest(HERE/"restore_received_git6.py")\n'+
   '        assert self.bound["received_git6_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_GIT6_PLAN.json")\n'+
   '        assert self.bound["received_original_validator_sha256"]==digest(HERE/"validate_received_originals.py")\n'+
   '        assert self.bound["received_case_sha256"]=={case:digest(HERE/"received-groups"/case/"CASE.json") for case in EXPECTED_RECEIVED_CASES}\n',
   "native complete104 input binding","controller");
 gate=one(gate,'        for result in (restored_result,extra_result):\n',I.native_extra_result_frame,
   "native requires both actual extension results and all104 pairs","controller");
 gate=one(gate,'len(self.receipts)==18 and len(self.accepted)==6','len(self.receipts)==15 and len(self.accepted)==5',"native exact15 stages and5 targets","controller");
 gate=one(gate,'"modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6,','"modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8,',"native full8 cardinality","controller");
 gate=one(gate,'"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,','"strict_compilations":5,"official_same_object_replays":5,"native_processes":15,',"native five strict pipelines","controller");
 gate=one(gate,'"old_source_object_files_unchanged":188,"old_module_builds":0,"old_module_replays":0,','"old_source_object_files_unchanged":208,"old_module_builds":0,"old_module_replays":0,',"native104 original pairs unchanged","controller");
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
 let currentReader=one(reader,'CACHE_PREFIX = "research/checkpoints/actual196-six-source-union94-native-preparation/origin-cache"',
   'CACHE_PREFIX = '+JSON.stringify(I.prefix+"/origin-cache"),"cache routing","reader");
 const manifest=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),entries=manifest.entries;
 check(Array.isArray(entries),"Complete cache address array");
 const counts=[entries.length,Object.keys(manifest.original_api_commits).length,entries.filter(e=>e.content_kind==="opaque_binary").length];
 check(eq(counts,[254,31,27]),"Fixed complete cache cardinalities");
 currentReader=one(currentReader,"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 180, 30, 17",
   "ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = "+counts.join(", "),"exact current cache cardinalities","reader");
 check(currentReader.slice(currentReader.indexOf("\ndef "))===reader.slice(reader.indexOf("\ndef ")),"All cache reader callable bodies literal");
 check(currentReader.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"'),"Derived preparation-prefix guard");
 files["git_origin_cache.py"]=currentReader;
 controller=one(controller,'"""Inactive six new modules with 94 verified import-only providers; no accepted proof replay."""',
   '"""Inactive five composition modules with 104 verified import-only providers; no accepted proof replay."""',"fixed gate description","controller");
 controller=one(controller,'SOURCE_PACKET="research/checkpoints/actual196-six-source-union94-native-preparation"','SOURCE_PACKET='+JSON.stringify(I.prefix),"current source packet","controller");
 controller=one(controller,'WORKFLOW=".github/workflows/research-serotine95-six-source-union94.yml"',
   'WORKFLOW=".github/workflows/research-serotine95-five-composition-union104.yml"',"current workflow route","controller");
 controller=replaceJsonGlobal(controller,"EXPECTED_MODULES",names,"controller");
 controller=replaceJsonGlobal(controller,"EXPECTED_ENDPOINTS",endpoints,"controller");
 controller=one(controller,"EXPECTED_OLD_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES",
   "EXPECTED_PREVIOUS_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES\n"+
   "EXPECTED_EXISTING_FOUR_MODULES="+JSON.stringify(existingPlan.module_order)+"\n"+
   "EXPECTED_RECEIVED_SIX_MODULES="+JSON.stringify(receivedPlan.module_order)+"\n"+
   "EXPECTED_RECEIVED_CASES="+JSON.stringify(receivedPlan.groups.map(g=>g.case_id))+"\n"+
   "EXPECTED_INTERMEDIATE_MODULES=EXPECTED_PREVIOUS_MODULES+EXPECTED_EXISTING_FOUR_MODULES\n"+
   "EXPECTED_OLD_MODULES="+JSON.stringify(JSON.parse(files["PROVIDER_UNION104.json"]).order),
   "literal94 plus exact10 fixed closure","controller");
 const descriptor=H(stable(targets)).sha256;
 controller=one(controller,'TARGET_DESCRIPTOR_SHA="4331002752342728f539b59e2433c46ceeee621ad7f231afb30ae392c15399bc"',
   "TARGET_DESCRIPTOR_SHA="+JSON.stringify(descriptor),"fixed five target descriptor","controller");
 check(controller.includes("RECOVERY_INPUTS_READY=True"),"Actual ready data only");
 const baselinePinsMatch=source.match(/^INPUT_PINS=(\{[\s\S]*?\n\})\n/m);
 check(!!baselinePinsMatch,"Baseline complete input pins");
 const newInputs=["PROVIDER_UNION98.json","PROVIDER_UNION104.json","restore_existing_git4.py","EXTRA_EXISTING_GIT4_PLAN.json",
   "restore_received_git6.py","EXTRA_RECEIVED_GIT6_PLAN.json","validate_received_originals.py",
   ...receivedPlan.groups.map(g=>g.case_file)];
 const inputPins={};
 for(const name of Object.keys(JSON.parse(baselinePinsMatch[1])).concat(newInputs)){
   check(typeof files[name]==="string","Complete current input "+name);inputPins[name]=H(files[name]);
 }
 controller=replaceJsonGlobal(controller,"INPUT_PINS",inputPins,"controller");
 function currentList(name){
   const m=source.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])\\n","m"));
   check(!!m,"Original file list "+name);
   const out=JSON.parse(m[1]).filter(x=>!x.startsWith("reviews/"))
     .map(x=>x==="prepare_six_union94_gate.py"?"prepare_five_union104_gate.py":
       x==="research-serotine95-six-source-union94.yml.txt"?"research-serotine95-five-composition-union104.yml.txt":x);
   out.push(...targets.map(t=>t.original_source_review.local_file),...newInputs);
   check(new Set(out).size===out.length,"Unique current file list "+name);return out;
 }
 const controlFiles=currentList("CONTROL_FILES"),executableInputs=currentList("EXECUTABLE_INPUT_FILES");
 controller=replaceJsonGlobal(controller,"CONTROL_FILES",controlFiles,"controller");
 controller=replaceJsonGlobal(controller,"EXECUTABLE_INPUT_FILES",executableInputs,"controller");
 let currentWorkflow=workflow;
 const workflowRules=[
   ["Verify six exterior modules against 94 restored accepted providers","Verify five composition modules against 104 restored accepted providers"],
   ["p196-serotine95-six-source-union94","p196-serotine95-five-composition-union104"],
   ["Check six reviewed modules, six endpoints and 94 accepted providers","Check five reviewed modules, eight endpoints and 104 accepted providers"],
   ["research/checkpoints/actual196-six-source-union94-native-preparation",I.prefix],
   ["prepare_six_union94_gate.py","prepare_five_union104_gate.py"],
   ["Restore the verified 91-provider base, three accepted Git members and original official runtime",
     "Restore the exact94-provider base, four existing and six received accepted providers"],
   ["Six strict compiles, official same-object replays and six full-type imported audits",
     "Five strict compiles, official same-object replays and eight full-type imported audits"]
 ];
 for(const [before,after]of workflowRules){check(currentWorkflow.includes(before),"Workflow frame "+before);currentWorkflow=currentWorkflow.split(before).join(after);}
 const syntaxOld=I.prefix+"/restore_received_git3.py\n";
 check(currentWorkflow.split(syntaxOld).length===2,"One syntax-check line");
 currentWorkflow=currentWorkflow.replace(syntaxOld,I.prefix+"/restore_received_git3.py "+I.prefix+"/restore_existing_git4.py "+I.prefix+"/restore_received_git6.py "+I.prefix+"/validate_received_originals.py\n");
 frames.push({file:"workflow",callable:null,label:"fixed FIVE104 routing counts and syntax inputs",before:workflow,after:currentWorkflow,rules:workflowRules});
 files["prepare_five_union104_gate.py"]=controller;
 files["research-serotine95-five-composition-union104.yml.txt"]=currentWorkflow;
 const now=blocks(controller),functionBindings=[];
 for(const [name,before]of Object.entries(old)){
   check(typeof now[name]==="string","Current callable "+name);
   const changed=before!==now[name];
   check(changed===["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(name),"Exact changed callable set "+name);
   functionBindings.push({name,changed,before:H(before),after:H(now[name]),literal_unchanged:!changed});
 }
 check(Object.keys(now).length===28,"27 complete current functions plus NativeGate");
 check(now.execute===old.execute&&now.native_limits===old.native_limits&&now.child_limits===old.child_limits&&now.collect===old.collect,"Official strict resource and collection functions literal");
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
 check(newMethods.stage===oldMethods.stage,"Entire strict compile/replay/audit stage unchanged");
 const roles=Object.fromEntries([...now.bind_control_review.matchAll(/^\s*"([a-z0-9_]+)": "([^"]+)"/gm)].map(m=>[m[1],m[2]]));
 check(Object.keys(roles).length===34,"34 concrete current control roles");
 return {schema:"p196-five104-generated-runtime-v1",received_ready:true,files,frames,
   function_bindings:functionBindings,method_bindings:methodBindings,roles,input_pins:inputPins,
   control_files:controlFiles,executable_input_files:executableInputs,target_descriptor_sha256:descriptor,cache_counts:counts,
   scope:{new_module_count:5,new_endpoint_count:8,new_native_stages:15,old_module_count:104,source_object_files:208,project_node_count:109},
   qualification:"Pure JavaScript source assembly. Python syntax, restoration, Lean/native stages and activation remain unexecuted."};
}
