function buildNextEightRuntime(input,H){
 const req=(v,m)=>{if(!v)throw Error(m);},json=x=>JSON.stringify(x,null,2)+"\n",canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const prefix=input.prefix,oldPrefix=input.baseline_prefix,controllerName="prepare_next_history_gate.py",workflowName="research-serotine95-next-history.yml.txt",frames=[],files={...input.files};
 let controller=input.controller.text,reader=input.reader.text,workflow=input.workflow.text;
 function patch(file,label,before,after,count=1){req(before!==after,"empty frame "+label);let text=file==="controller"?controller:file==="reader"?reader:workflow;req(text.split(before).length-1===count,"frame count "+label);text=text.split(before).join(after);frames.push({file,label,before,after,count});if(file==="controller")controller=text;else if(file==="reader")reader=text;else workflow=text;}
 function globalValue(name,value){const re=new RegExp("^"+name+"=(\\[[\\s\\S]*?\\]|\\{[\\s\\S]*?^\\}|\\\"[^\\\"\\n]*\\\")\\n","m"),m=controller.match(re);req(m,"global "+name);patch("controller","global "+name,m[0],name+"="+JSON.stringify(value,null,1)+"\n");}
 patch("reader","current cache prefix",'CACHE_PREFIX = "'+oldPrefix+'/origin-cache"','CACHE_PREFIX = "'+prefix+'/origin-cache"');
 patch("reader","exact current cache counts","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 254, 31, 27","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 346, 57, 36");
 files["git_origin_cache.py"]=reader;
 const targets=input.targets,union114=JSON.parse(files["PROVIDER_UNION114.json"]),union104=JSON.parse(files["PROVIDER_UNION104.json"]),union110=JSON.parse(files["PROVIDER_UNION110.json"]),union111=JSON.parse(files["PROVIDER_UNION111.json"]),history6=JSON.parse(files["EXTRA_RECEIVED_HISTORY6_PLAN.json"]),existing3=JSON.parse(files["EXTRA_EXISTING_HISTORY3_PLAN.json"]),git1=JSON.parse(files["EXTRA_RECEIVED_GIT1_PLAN.json"]);
 const scope=JSON.parse(files["scope.json"]);scope.actual_data_binding=input.data_binding;req(scope.actual_data_snapshot===input.data_core&&scope.origin_cache_snapshot_binding_pending===false,"actual cache DATA bound");files["scope.json"]=json(scope);
 const oldRoles=input.baseline_contract.roles,roleFiles=Object.fromEntries(Object.entries(oldRoles).map(([role,p])=>[role,p.path.slice(oldPrefix.length+1)]));
 roleFiles.controller=controllerName;roleFiles.workflow=workflowName;roleFiles.complete_provider_union="PROVIDER_UNION114.json";
 Object.assign(roleFiles,{
  base104_provider_union:"PROVIDER_UNION104.json",
  received_history6_restorer:"restore_received_history6.py",
  received_history6_restoration_plan:"EXTRA_RECEIVED_HISTORY6_PLAN.json",
  received_history6_provider_union:"PROVIDER_UNION110.json",
  received_history_case_521550:"received-history-groups/run-52155028193/CASE.json",
  received_history_case_521484:"received-history-groups/run-52148455639/CASE.json",
  received174_restorer:"restore_received_git1.py",
  received174_restoration_plan:"EXTRA_RECEIVED_GIT1_PLAN.json",
  received174_original_case:"RECEIVED174_ORIGINAL_CASE.json",
  before_existing3_provider_union:"PROVIDER_UNION111.json",
  existing_history3_restorer:"restore_existing_history3.py",
  existing_history3_restoration_plan:"EXTRA_EXISTING_HISTORY3_PLAN.json",
  source_review_contract:"source_review_contract.py",
  full_type_inventory:"FULL_TYPE_INVENTORY.json"
 });
 const addedInputs=Object.values(roleFiles).filter(n=>!Object.values(oldRoles).some(p=>p.path===oldPrefix+"/"+n)&&!["controller","workflow"].map(k=>roleFiles[k]).includes(n));
 const pinNames=[...new Set([...Object.keys(input.input_pins),...addedInputs])];
 const inputPins=Object.fromEntries(pinNames.map(n=>{req(typeof files[n]==="string","complete input "+n);return[n,H(files[n])];}));
 const mappedList=list=>list.filter(n=>!n.startsWith("source-reviews/")).map(n=>n==="prepare_five_union104_gate.py"?controllerName:n==="research-serotine95-five-composition-union104.yml.txt"?workflowName:n);
 const currentReviews=targets.map(t=>t.original_source_review.local_file);
 const controlFiles=[...new Set([...mappedList(input.control_files),...addedInputs,...currentReviews])];
 const executableFiles=[...new Set([...mappedList(input.executable_files),...addedInputs,...currentReviews])];
 patch("controller","module summary",'"""Inactive five composition modules with 104 verified import-only providers; no accepted proof replay."""','"""Inactive eight history modules with 114 verified import-only providers; no accepted proof replay."""');
 patch("controller","source packet",'SOURCE_PACKET="'+oldPrefix+'"','SOURCE_PACKET="'+prefix+'"');
 patch("controller","workflow filename",'WORKFLOW=".github/workflows/research-serotine95-five-composition-union104.yml"','WORKFLOW=".github/workflows/research-serotine95-next-history.yml"');
 globalValue("EXPECTED_MODULES",targets.map(t=>t.module));globalValue("EXPECTED_ENDPOINTS",targets.flatMap(t=>t.endpoints));
 const oldModulesMatch=controller.match(/^EXPECTED_OLD_MODULES=(\[[\s\S]*?\])\n/m);req(oldModulesMatch,"old module list");
 patch("controller","provider phases",oldModulesMatch[0],
  "EXPECTED_BASE104_MODULES="+JSON.stringify(union104.order)+"\n"+
  "EXPECTED_HISTORY6_MODULES="+JSON.stringify(history6.module_order)+"\n"+
  "EXPECTED_HISTORY_CASES="+JSON.stringify(history6.groups.map(g=>g.case_id))+"\n"+
  "EXPECTED_UNION110_MODULES="+JSON.stringify(union110.order)+"\n"+
  "EXPECTED_RECEIVED174_MODULES="+JSON.stringify(git1.module_order)+"\n"+
  "EXPECTED_UNION111_MODULES="+JSON.stringify(union111.order)+"\n"+
  "EXPECTED_HISTORY3_MODULES="+JSON.stringify(existing3.module_order)+"\n"+
  "EXPECTED_OLD_MODULES="+JSON.stringify(union114.order)+"\n");
 globalValue("TARGET_DESCRIPTOR_SHA",H(JSON.stringify(canon(targets))).sha256);
 globalValue("INPUT_PINS",inputPins);globalValue("CONTROL_FILES",controlFiles);globalValue("EXECUTABLE_INPUT_FILES",executableFiles);
 for(const[before,after]of[
 ['scope["schema"]=="p196-five-composition-union104-fixed-scope-v1"','scope["schema"]=="p196-next-eight-union114-fixed-scope-v1"'],
 ['scope["new_module_count"]==5 and scope["new_endpoint_count"]==8','scope["new_module_count"]==8 and scope["new_endpoint_count"]==11'],
 ['scope["old_module_count"]==scope["provider_union_count"]==104 and scope["new_native_stages"]==15','scope["old_module_count"]==scope["provider_union_count"]==114 and scope["new_native_stages"]==24'],
 ['scope["portable_provider_ready_count"]==104','scope["portable_provider_ready_count"]==114'],
 ['BLOCKED: fixed FIVE104 scope is not frozen','BLOCKED: fixed NEXT8 scope is not frozen']])patch("controller","scope "+before,before,after);
 patch("controller","new scope readiness",'    assert scope["portable_provider_ready_count"]==114\n','    assert scope["portable_provider_ready_count"]==114\n    assert scope["received_history6_restoration_binding_pending"] is False\n    assert scope["received174_restoration_binding_pending"] is False and scope["existing_history3_restoration_binding_pending"] is False\n    assert scope["origin_cache_snapshot_binding_pending"] is False\n');
 for(const[before,after]of[
 ['review["schema"]=="p196-five-composition-union104-control-review-v1"','review["schema"]=="p196-next-eight-union114-control-review-v1"'],
 ['review["new_module_count"]==5 and review["new_endpoint_count"]==8','review["new_module_count"]==8 and review["new_endpoint_count"]==11'],
 ['review["old_module_count"]==104 and review["new_native_stages"]==15','review["old_module_count"]==114 and review["new_native_stages"]==24']])patch("controller","review "+before,before,after);
 const extraLiterals={base104_restoration_preserved:true,received_history6_ready:true,accepted174_restoration_ready:true,retained94_certificate_exact:true,existing_history3_ready:true,canonical_prefix_trace_key_preserved:true,physical_portable_inventory_exact:true,source_review_representations_exact:true,origin_cache_prefix_coupled:true,native_stage_body_preserved:true};
 const anchor='    assert review["source_review_schemas_exact"] is True\n';
 patch("controller","current control assertions",anchor,anchor+Object.keys(extraLiterals).map(k=>'    assert review['+JSON.stringify(k)+'] is True\n').join(""));
 const expectedMatch=controller.match(/    expected=\{[\s\S]*?\n    \}\n    for role,name in expected\.items\(\):/);req(expectedMatch,"role map");
 patch("controller","complete current role map",expectedMatch[0],"    expected="+JSON.stringify(roleFiles,null,4).replace(/\n/g,"\n    ")+"\n    for role,name in expected.items():");
 patch("controller","active workflow allowlist",'"research-serotine95-five-composition-union104.yml","research-serotine95-metadata.yml"','"research-serotine95-next-history.yml","research-serotine95-metadata.yml"');
 patch("controller","workflow current template",'(HERE/"research-serotine95-five-composition-union104.yml.txt").read_bytes()','(HERE/"'+workflowName+'").read_bytes()');
 for(const[before,after]of[
 ['project["schema"]=="p196-five-composition-union104-project-closure-v1"','project["schema"]=="p196-next-eight-union114-project-closure-v1"'],
 ['project["old_module_count"]==104 and project["new_module_count"]==5','project["old_module_count"]==114 and project["new_module_count"]==8'],
 ['project["new_endpoint_count"]==8 and project["new_native_stages"]==15','project["new_endpoint_count"]==11 and project["new_native_stages"]==24']])patch("controller","project "+before,before,after);
 const topologyAnchor='    assert set(EXPECTED_MODULES).isdisjoint(EXPECTED_OLD_MODULES)\n';patch("controller","new preflight restoration phases",topologyAnchor,input.preflight_extension+topologyAnchor);
 patch("controller","source schema allowlist",'    assert schemas["schema"]=="p196-five104-source-review-schema-allowlist-v1"\n    assert schemas["allowed"]==["p196-independent-source-api-review-v1"]\n','    assert schemas["schema"]=="p196-next-eight-source-review-schema-allowlist-v1"\n    assert schemas["allowed"]==["p196-independent-source-api-review-v1","p196-root95-oldest-forward-r1-genuine-review-v1"]\n');
 const schemaAnchor='    assert all(s in schemas["allowed"] for s in schemas["per_module"].values())\n';
 patch("controller","pinned source review adapter",schemaAnchor,schemaAnchor+
 '    assert set(schemas["representation_per_module"])==set(schemas["explicit_imported_types_representation_per_module"])==set(EXPECTED_MODULES)\n'+
 '    review_contract_path=HERE/"source_review_contract.py"\n'+
 '    check(review_contract_path,INPUT_PINS["source_review_contract.py"]["sha256"],INPUT_PINS["source_review_contract.py"]["bytes"])\n'+
 '    review_spec=importlib.util.spec_from_file_location("r95_next8_source_review_contract",review_contract_path)\n'+
 '    source_review_contract=importlib.util.module_from_spec(review_spec)\n    review_spec.loader.exec_module(source_review_contract)\n'+
 '    full_inventory=json.loads((HERE/"FULL_TYPE_INVENTORY.json").read_text())\n'+
 '    assert full_inventory["new_module_count"]==8 and full_inventory["new_endpoint_count"]==11\n'+
 '    assert [row["module"] for row in full_inventory["modules"]]==EXPECTED_MODULES\n');
 const first=controller.indexOf('        assert 0<=index<len(EXPECTED_MODULES)==5\n'),last=controller.indexOf('        assert public==expanded\n',first)+('        assert public==expanded\n').length;req(first>=0&&last>first,"old standard review block");
 patch("controller","exact selected source representation adapter",controller.slice(first,last),
 '        assert 0<=index<len(EXPECTED_MODULES)==8\n'+
 '        current_review=source_review_contract.validate(reviewed,target,body,audit,schemas)\n'+
 '        inventory_row=full_inventory["modules"][index]\n'+
 '        assert inventory_row["endpoints"]==target["endpoints"]\n'+
 '        assert current_review["full_public_types"]==inventory_row["full_public_types"]\n'+
 '        assert current_review["full_expanded_types"]==inventory_row["full_expanded_types"]\n');
 const phaseCounts='"provider_union_count":104,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,';
 patch("controller","phase counts",phaseCounts,'"provider_union_count":114,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,\n            "received_history6_provider_count":6,"received174_provider_count":1,"existing_history3_provider_count":3,',2);
 for(const[before,after]of[
 ['assert len(current_by104)==104 and set(current_by104)==set(EXPECTED_OLD_MODULES)','assert len(current_by104)==104 and set(current_by104)==set(EXPECTED_BASE104_MODULES)'],
 ['assert union104["order"]==EXPECTED_OLD_MODULES','assert union104["order"]==EXPECTED_BASE104_MODULES'],
 ['assert len(old)==104 and set(old)==set(EXPECTED_OLD_MODULES)','assert len(old)==104 and set(old)==set(EXPECTED_BASE104_MODULES)']])patch("controller","retain104 "+before,before,after);
 const prepareAnchor='    provider=provider_module()\n    config={"archives":closure["providers"],"runtime":closure["runtime"]}\n';patch("controller","new prepare phases",prepareAnchor,input.prepare_extension+prepareAnchor);
 patch("controller","complete114 dependency count","assert len(dependencies)==104 and set(dependencies)==set(EXPECTED_OLD_MODULES)","assert len(dependencies)==114 and set(dependencies)==set(EXPECTED_OLD_MODULES)");
 patch("controller","complete provider union result",'"provider_union_sha256":digest(HERE/"PROVIDER_UNION104.json")','"provider_union_sha256":digest(HERE/"PROVIDER_UNION114.json")');
 const recordAnchor='            "received_original_validator_sha256":digest(HERE/"validate_received_originals.py"),\n';patch("controller","bound new restoration evidence",recordAnchor,input.context_fields+recordAnchor);
 patch("controller","complete old module count",'"old_module_count":104,"provider_union_count":114','"old_module_count":114,"provider_union_count":114');
 patch("controller","complete source object files",'"source_object_files":208,"lake_trace_synthesized":False','"source_object_files":228,"lake_trace_synthesized":False');
 patch("controller","native complete114 count",'self.bound["old_module_count"]==self.bound["provider_union_count"]==104 and len(self.bound["dependencies"])==104','self.bound["old_module_count"]==self.bound["provider_union_count"]==114 and len(self.bound["dependencies"])==114');
 patch("controller","native complete228 files",'self.bound["source_object_files"]==208 and self.bound["receiver_original_requests"]==0','self.bound["source_object_files"]==228 and self.bound["receiver_original_requests"]==0');
 patch("controller","native final union",'self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION104.json")','self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION114.json")');
 const resultsAnchor='        for result in (restored_result,extra_result,existing_git4_result,received_git6_result):\n';
 patch("controller","native new restoration checks",resultsAnchor,input.native_extension+'        for result in (restored_result,extra_result,existing_git4_result,received_git6_result,history6_result,retained94,received174_result,existing3_result):\n');
 patch("controller","complete24 stages8 targets",'assert len(self.receipts)==15 and len(self.accepted)==5','assert len(self.receipts)==24 and len(self.accepted)==8');
 patch("controller","complete11 full endpoints",'"modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8','"modules":self.accepted,"endpoint_count":11,"explicit_imported_types":11');
 patch("controller","complete8 compile replay",'"strict_compilations":5,"official_same_object_replays":5,"native_processes":15','"strict_compilations":8,"official_same_object_replays":8,"native_processes":24');
 patch("controller","complete228 immutable source/object files",'"old_source_object_files_unchanged":208','"old_source_object_files_unchanged":228');
 patch("workflow","current prefix",oldPrefix,prefix,input.workflow.text.split(oldPrefix).length-1);
 patch("workflow","current controller filename","prepare_five_union104_gate.py",controllerName,workflow.split("prepare_five_union104_gate.py").length-1);
 for(const[before,after]of[
 ["Verify five composition modules against 104 restored accepted providers","Verify eight history modules against 114 restored accepted providers"],
 ["p196-serotine95-five-composition-union104","p196-serotine95-next-history"],
 ["Check five reviewed modules, eight endpoints and 104 accepted providers","Check eight reviewed modules, eleven endpoints and 114 accepted providers"],
 ["Restore the exact94-provider base, four existing and six received accepted providers","Restore exact104, six received, accepted174 and three existing providers"],
 ["Five strict compiles, official same-object replays and eight full-type imported audits","Eight strict compiles, official same-object replays and eleven full-type imported audits"]])patch("workflow","workflow label "+before,before,after);
 const syntaxAnchor=prefix+"/validate_received_originals.py\n";
 patch("workflow","syntax-check current integration inputs",syntaxAnchor,prefix+"/validate_received_originals.py "+["git_origin_cache.py","source_review_contract.py","restore_received_history6.py","restore_received_git1.py","restore_existing_history3.py"].map(n=>prefix+"/"+n).join(" ")+"\n");
 files[controllerName]=controller;files[workflowName]=workflow;
 const rolePins=Object.fromEntries(Object.entries(roleFiles).map(([role,name])=>{req(typeof files[name]==="string","role body "+role);return[role,{path:prefix+"/"+name,...H(files[name])}];}));
 const contract={...input.baseline_contract,schema:"p196-next-eight-union114-review-contract-v1",required_report_schema:"p196-next-eight-union114-control-review-v1",reviewed_commit:null,source_identity_binding_pending:true,new_module_count:8,new_endpoint_count:11,old_module_count:114,new_native_stages:24,target_descriptor_sha256:H(JSON.stringify(canon(targets))).sha256,required_literals:{...input.baseline_contract.required_literals,...extraLiterals},roles:rolePins,current_approval:null,future_activation_base:null,actual_data_core:input.data_core,actual_data_final:input.data_binding,actual_installer_core:input.restoration_core,source_intake_final:input.source_intake_final,review_requirements:[...input.baseline_contract.review_requirements,"Exact104→110→111→114 integration with retained94 certificate for literal git1.","Exact selected source-report schema/type/count representations, every declared origin/Git alias, and current90d print-only v0 authority.","Existing Prefix key/trace and Physical43-member portable inventory; no Foundation substitution.","Current cache346/57/36 with derived manifest prefix and complete current snapshot binding."],author_disclosure:"Incoming authored current integration, current source-review contract, two new restorers and cache assembly. Prior accepted sources and provider implementations retain their recorded authorship. Current independent controls remain pending."};
 files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 const sourceBlocks=text=>Object.fromEntries([...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)].map((m,i,a)=>[m[1],text.slice(m.index,a[i+1]?.index??text.length)]));
 const beforeBlocks=sourceBlocks(input.controller.text),afterBlocks=sourceBlocks(controller),changed=Object.keys(beforeBlocks).filter(k=>beforeBlocks[k]!==afterBlocks[k]),unchanged=Object.keys(beforeBlocks).filter(k=>beforeBlocks[k]===afterBlocks[k]);
 const stage=block=>block.slice(block.indexOf("    def stage("),block.indexOf("    def execute("));req(stage(beforeBlocks.NativeGate)===stage(afterBlocks.NativeGate),"strict NativeGate.stage literal");
 let inverse={controller,reader,workflow};for(const f of [...frames].reverse()){req(inverse[f.file].split(f.after).length-1===f.count,"unique inverse "+f.label);inverse[f.file]=inverse[f.file].split(f.after).join(f.before);}
 req(inverse.controller===input.controller.text&&inverse.reader===input.reader.text&&inverse.workflow===input.workflow.text,"whole program inverses");
 return {files,controller,reader,workflow,contract,scope,frames,changed_blocks:changed,unchanged_blocks:unchanged,role_files:roleFiles,input_pins:inputPins,control_files:controlFiles,executable_files:executableFiles,whole_inverse:true,strict_stage_literal:true};
}