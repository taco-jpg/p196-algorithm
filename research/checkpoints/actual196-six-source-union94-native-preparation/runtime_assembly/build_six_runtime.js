"use strict";
function buildSixRuntime(input,H,R) {
  const J=x=>JSON.stringify(x,null,2)+"\n";
  const prefix=input.prefix;
  const files={...input.baseline.support};
  const prep=input.preparation;
  const authority=input.extra3_authority;
  if(!authority||authority.portable_custody_ready!==true||authority.actual_restorer_and_plan_bound!==true)
    throw Error("SIX runtime generation is blocked on the actual exact-three restoration packet");
  const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  for(const role of ["restorer","plan"]) {
    const a=authority[role],name=role==="restorer"?"restore_received_git3.py":"EXTRA_PROVIDER_RESTORATION_PLAN.json";
    if(!a||!hex40(a.commit)||typeof a.path!=="string"||typeof prep[name]!=="string")
      throw Error("Missing actual "+role+" origin");
    const p=H(prep[name]);
    if(p.bytes!==a.bytes||p.sha256!==a.sha256||p.git_blob!==a.git_blob)
      throw Error("Exact-three "+role+" authority mismatch");
  }
  const actualCache=JSON.parse(prep["ORIGIN_CACHE_BINDING.json"]);
  if(!hex40(actualCache.snapshot_commit)||actualCache.status!=="ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING")
    throw Error("Current SIX cache snapshot must be actually bound");
  if(!input.preceding||!hex40(input.preceding.eight.actual_retirement.sha)||
    !hex40(input.preceding.receiving_retirement.sha)||!hex40(input.preceding.carrier_final)||
    input.preceding.receiving_retirement.sha!==actualCache.snapshot_actual_metadata.parents[0].sha||
    input.future.activation_base!==null||input.future.root_control_review!==null||input.future.independent_control_review!==null)
    throw Error("SIX assembly requires actual completed custody and keeps activation/current controls pending");
  const scope=JSON.parse(prep["scope.json"]);
  const union=JSON.parse(prep["PROVIDER_UNION94.json"]);
  const base=JSON.parse(files["PROVIDER_UNION.json"]);
  const extraModules=union.order.slice(91);
  const requiredExtra=["P196.Actual196NongrowthAdjacency.TenEightFourObstruction",
    "P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction",
    "P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"];
  if(base.provider_count!==91||union.provider_count!==94||union.providers.length!==94||
    R.stable(union.providers.slice(0,91))!==R.stable(base.providers)||
    R.stable(extraModules)!==R.stable(requiredExtra))
    throw Error("The fixed 91 plus accepted-three provider boundary differs");
  for(const row of union.providers.slice(91)) for(const role of ["source","object"]) {
    const item=row[role];
    if(!item||!hex40(item.commit)||!hex40(item.git_blob)||typeof item.path!=="string"||
      !Number.isInteger(item.bytes)||item.bytes<=0||!/^[0-9a-f]{64}$/.test(item.sha256))
      throw Error("Unbound original provider bytes "+row.module+" "+role);
  }
  if(scope.extra3_restoration_binding_pending!==false||
    scope.targets.length!==6||scope.targets.some(t=>requiredExtra.includes(t.module)))
    throw Error("SIX selection or restoration readiness differs");
  const controllerName="prepare_six_union94_gate.py";
  const workflowName="research-serotine95-six-source-union94.yml.txt";
  const workflowPath=".github/workflows/"+workflowName.slice(0,-4);
  const requiredPrep=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json",
    "FULL_PUBLIC_TYPES.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","PROVIDER_UNION94.json",
    "EXTRA_PROVIDER_RESTORATION_PLAN.json","restore_received_git3.py",
    "GIT_ORIGIN_CACHE_MANIFEST.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json"];
  for(const n of requiredPrep) files[n]=prep[n];
  for(const t of scope.targets) for(const n of [t.source_path.slice(prefix.length+1),t.audit_path.slice(prefix.length+1),t.original_source_review.local_file]) files[n]=prep[n];
  const frames=[];
  let controller=input.baseline.controller, workflow=input.baseline.workflow;
  function apply(file,id,before,after) {
    let text=file===controllerName?controller:workflow;
    if(!before||before===after||text.split(before).length!==2) throw Error("Invalid unique frame "+id);
    text=text.replace(before,after);
    frames.push({file,id,before,after});
    if(file===controllerName)controller=text;else workflow=text;
  }
  function cf(id,before,after){apply(controllerName,id,before,after);}
  function wf(id,before,after){apply(workflowName,id,before,after);}
  function cfMatch(id,re,after){const m=controller.match(re);if(!m)throw Error("Missing "+id);cf(id,m[0],after);}
  const modules=scope.targets.map(t=>t.module), endpoints=scope.targets.flatMap(t=>t.endpoints);
  const descriptor=H(R.stable(scope.targets)).sha256;
  cf("purpose", '"""Inactive nine new modules with 91 verified import-only providers; no accepted proof replay."""',
    '"""Inactive six new modules with 94 verified import-only providers; no accepted proof replay."""');
  cf("source-packet",'SOURCE_PACKET="'+input.baseline.source_prefix+'"','SOURCE_PACKET="'+prefix+'"');
  cf("workflow-path",'WORKFLOW=".github/workflows/research-serotine134-nine-source-union91.yml"','WORKFLOW="'+workflowPath+'"');
  cfMatch("fixed-modules",/EXPECTED_MODULES=\[[\s\S]*?\n\]/,"EXPECTED_MODULES="+JSON.stringify(modules,null,1));
  cfMatch("fixed-endpoints",/EXPECTED_ENDPOINTS=\[[\s\S]*?\n\]/,"EXPECTED_ENDPOINTS="+JSON.stringify(endpoints,null,1));
  cf("base-module-name","EXPECTED_OLD_MODULES=[","EXPECTED_BASE_MODULES=[");
  cf("complete-provider-order","EXPECTED_LEGACY_MODULES=[",
    "EXPECTED_EXTRA_MODULES="+JSON.stringify(extraModules,null,1)+"\nEXPECTED_OLD_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES\nEXPECTED_LEGACY_MODULES=[");
  cfMatch("target-descriptor",/TARGET_DESCRIPTOR_SHA="[0-9a-f]{64}"/,'TARGET_DESCRIPTOR_SHA="'+descriptor+'"');
  const oldPins=JSON.parse(controller.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]);
  const pins={};
  for(const n of Object.keys(oldPins)) {
    if(typeof files[n]!=="string")throw Error("Missing pinned input "+n);
    const pin=H(files[n]);pins[n]=("git_blob" in oldPins[n])?pin:{bytes:pin.bytes,sha256:pin.sha256};
  }
  for(const n of ["PROVIDER_UNION94.json","restore_received_git3.py","EXTRA_PROVIDER_RESTORATION_PLAN.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"])pins[n]=H(files[n]);
  cfMatch("input-pins",/INPUT_PINS=\{[\s\S]*?\n\}/,"INPUT_PINS="+JSON.stringify(pins,null,1));
  const reviewFiles=scope.targets.map(t=>t.original_source_review.local_file);
  function fileList(name) {
    const re=new RegExp(name+"=\\[[\\s\\S]*?\\n\\]");
    const old=JSON.parse(controller.match(re)[0].slice(name.length+1));
    const next=old.filter(n=>!n.startsWith("reviews/")).map(n=>n==="prepare_nine_union91_gate.py"?controllerName:
      n==="research-serotine134-nine-source-union91.yml.txt"?workflowName:n);
    const insertion=next.indexOf("git_origin_cache.py");
    next.splice(insertion,0,...reviewFiles);
    next.push("PROVIDER_UNION94.json","restore_received_git3.py","EXTRA_PROVIDER_RESTORATION_PLAN.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
    if(new Set(next).size!==next.length)throw Error("Duplicate file list "+name);
    cfMatch(name,re,name+"="+JSON.stringify(next,null,1));
    return next;
  }
  const controlFiles=fileList("CONTROL_FILES"), executableFiles=fileList("EXECUTABLE_INPUT_FILES");
  function block(name,transform) {
    const before=R.blocks(controller).list.find(x=>x.name===name)?.body;
    if(!before)throw Error("Missing callable "+name);
    const after=transform(before);
    cf("callable:"+name,before,after);
  }
  function replaceOne(text,before,after) {
    if(text.split(before).length!==2)throw Error("Nonunique local frame "+before.slice(0,90));
    return text.replace(before,after);
  }
  block("load_scope",body=>{
    body=replaceOne(body,"p196-r134-nine-source-union91-fixed-scope-v1","p196-six-source-union94-fixed-scope-v1");
    body=replaceOne(body,'scope["new_module_count"]==9 and scope["new_endpoint_count"]==9','scope["new_module_count"]==6 and scope["new_endpoint_count"]==6');
    body=replaceOne(body,'scope["old_module_count"]==scope["provider_union_count"]==91 and scope["new_native_stages"]==27','scope["old_module_count"]==scope["provider_union_count"]==94 and scope["new_native_stages"]==18');
    return replaceOne(body,"BLOCKED: fixed NINE scope is not frozen","BLOCKED: fixed SIX scope is not frozen");
  });
  const roles={
    controller:controllerName,original_provider:"original_provider.py",workflow:workflowName,
    project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",
    original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",
    additional_original_restorer:"restore_original_members.py",union_restorer:"restore_union91.py",
    provider_union:"PROVIDER_UNION.json",carrier_manifest:"CARRIER85_MANIFEST.json",
    carrier_inventory:"CARRIER85_INVENTORY.json",carrier_native_acceptances:"CARRIER85_NATIVE_ACCEPTANCES.json",
    receiving_binding:"RECEIVING_BINDING.json",received1912:"RECEIVED_1912.json",
    receiving_expected_plan:"RECEIVER_EXPECTED_PLAN.json",native1912_expected:"NATIVE_1912_EXPECTED.json",
    origin_cache_adapter:"git_origin_cache.py",origin_cache_binding:"ORIGIN_CACHE_BINDING.json",
    origin_cache_manifest:"GIT_ORIGIN_CACHE_MANIFEST.json",complete_provider_union:"PROVIDER_UNION94.json",
    existing_git_restorer:"restore_received_git3.py",existing_git_restoration_plan:"EXTRA_PROVIDER_RESTORATION_PLAN.json",
    source_review_schema_allowlist:"SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"};
  block("bind_control_review",body=>{
    body=replaceOne(body,"p196-r134-nine-source-union91-control-review-v1","p196-six-source-union94-control-review-v1");
    body=replaceOne(body,'review["new_module_count"]==9 and review["new_endpoint_count"]==9','review["new_module_count"]==6 and review["new_endpoint_count"]==6');
    body=replaceOne(body,'review["old_module_count"]==91 and review["new_native_stages"]==27','review["old_module_count"]==94 and review["new_native_stages"]==18');
    body=replaceOne(body,'    assert review["received1912_binding_ready"] is True\n',
      '    assert review["received1912_binding_ready"] is True\n'+
      '    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True\n'+
      '    assert review["extra_provider_original_authority_preserved"] is True\n'+
      '    assert review["source_review_schemas_exact"] is True\n');
    const m=body.match(/    expected=\{[\s\S]*?\n    \}/);if(!m)throw Error("Role map");
    const formatted=JSON.stringify(roles,null,4).split("\n").map((x,i)=>i?"    "+x:x).join("\n");
    return replaceOne(body,m[0],"    expected="+formatted);
  });
  block("preflight",body=>{
    body=replaceOne(body,'{"research-serotine134-nine-source-union91.yml","research-serotine95-metadata.yml"}',
      '{"'+workflowName.slice(0,-4)+'","research-serotine95-metadata.yml"}');
    body=replaceOne(body,'HERE/"research-serotine134-nine-source-union91.yml.txt"','HERE/"'+workflowName+'"');
    body=replaceOne(body,"p196-r134-nine-source-union91-project-closure-v1","p196-six-source-union94-project-closure-v1");
    body=replaceOne(body,'project["old_module_count"]==91 and project["new_module_count"]==9','project["old_module_count"]==94 and project["new_module_count"]==6');
    body=replaceOne(body,'project["new_endpoint_count"]==9 and project["new_native_stages"]==27','project["new_endpoint_count"]==6 and project["new_native_stages"]==18');
    body=replaceOne(body,'provider_union=json.loads((HERE/"PROVIDER_UNION.json").read_text())',
      'provider_union=json.loads((HERE/"PROVIDER_UNION94.json").read_text())\n'+
      '    base_union=json.loads((HERE/"PROVIDER_UNION.json").read_text())\n'+
      '    assert base_union["provider_count"]==91 and base_union["order"]==EXPECTED_BASE_MODULES\n'+
      '    assert provider_union["provider_count"]==94 and provider_union["order"][91:]==EXPECTED_EXTRA_MODULES\n'+
      '    assert provider_union["providers"][:91]==base_union["providers"]\n'+
      '    extra_plan=json.loads((HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json").read_text())\n'+
      '    assert extra_plan["schema"]=="p196-six-received-git3-restoration-plan-v1"\n'+
      '    assert [p["module"] for p in extra_plan["providers"]]==EXPECTED_EXTRA_MODULES\n'+
      '    assert extra_plan["provider_count_before"]==91 and extra_plan["provider_count_after"]==94\n'+
      '    assert extra_plan["original_endpoint_requests"]==extra_plan["accepted_proof_replays"]==0');
    body=replaceOne(body,'    for index,target in enumerate(scope["targets"]):\n',
      '    schemas=json.loads((HERE/"SOURCE_REVIEW_SCHEMA_ALLOWLIST.json").read_text())\n'+
      '    assert schemas["schema"]=="p196-six-source-review-schema-allowlist-v1"\n'+
      '    assert schemas["allowed"]==["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"]\n'+
      '    assert set(schemas["per_module"])==set(EXPECTED_MODULES)\n'+
      '    assert schemas["per_module"]=={t["module"]:t["source_review_schema"] for t in scope["targets"]}\n'+
      '    assert all(s in schemas["allowed"] for s in schemas["per_module"].values())\n'+
      '    for index,target in enumerate(scope["targets"]):\n');
    body=replaceOne(body,'assert 0<=index<len(EXPECTED_MODULES)==9','assert 0<=index<len(EXPECTED_MODULES)==6');
    body=replaceOne(body,"            assert namespace_start < match.start() < namespace_end\n            assert command in target[\"endpoints\"] or re.fullmatch(r\"[A-Za-z_][A-Za-z0-9_]*\",command)\n            resolved.append(command if \".\" in command else target[\"module\"]+\".\"+command)\n","            if command in target[\"endpoints\"]:\n                resolved.append(command)\n            else:\n                assert re.fullmatch(r\"[A-Za-z_][A-Za-z0-9_]*\",command)\n                assert namespace_start < match.start() < namespace_end\n                resolved.append(target[\"module\"]+\".\"+command)\n");
    body=replaceOne(body,'assert reviewed["schema"]=="p196-independent-source-api-review-v1"',
      'assert reviewed["schema"]==target["source_review_schema"]==schemas["per_module"][target["module"]]');
    body=replaceOne(body,'"provider_union_count":91,"legacy_module_count":6,"legacy_graft_count":111,',
      '"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,\n'+
      '        "legacy_module_count":6,"legacy_graft_count":111,');
    return body;
  });
  block("prepare",body=>{
    body=replaceOne(body,'    assert set(old)==set(EXPECTED_OLD_MODULES)\n',
      '    assert set(old)==set(EXPECTED_BASE_MODULES) and len(old)==91\n'+
      '    base_old=canonical_json(old)\n'+
      '    extra_path=HERE/"restore_received_git3.py"\n'+
      '    check(extra_path,INPUT_PINS["restore_received_git3.py"]["sha256"],INPUT_PINS["restore_received_git3.py"]["bytes"])\n'+
      '    extra_spec=importlib.util.spec_from_file_location("r95_received_git3_restore",extra_path)\n'+
      '    restore_received_git3=importlib.util.module_from_spec(extra_spec)\n'+
      '    extra_spec.loader.exec_module(restore_received_git3)\n'+
      '    extra_result=restore_received_git3.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)\n'+
      '    assert extra_result["status"]=="VERIFIED_RECEIVED_GIT3_DATA_ONLY"\n'+
      '    assert extra_result["base_provider_count"]==91 and extra_result["extra_provider_count"]==3\n'+
      '    assert extra_result["provider_count"]==94 and extra_result["source_object_files"]==6\n'+
      '    assert extra_result["original_artifact_requests"]==extra_result["accepted_proof_processes"]==extra_result["native_processes"]==extra_result["ref_mutations"]==0\n'+
      '    assert extra_result["canonical_keys_created"]==extra_result["trace_files_created"]==0\n'+
      '    assert list(extra_result["providers"])==EXPECTED_EXTRA_MODULES\n'+
      '    union94=json.loads((HERE/"PROVIDER_UNION94.json").read_text())\n'+
      '    by_module={row["module"]:row for row in union94["providers"]}\n'+
      '    assert len(by_module)==94 and set(by_module)==set(EXPECTED_OLD_MODULES)\n'+
      '    for module in EXPECTED_EXTRA_MODULES:\n'+
      '        assert module not in old\n'+
      '        entry=extra_result["providers"][module]\n'+
      '        row=by_module[module]\n'+
      '        assert entry["imports"]==row["imports"] and row["restoration"]=="received_git3"\n'+
      '        assert row["accepted_key"] is None\n'+
      '        for role,suffix in (("source",".lean"),("object",".olean")):\n'+
      '            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}\n'+
      '            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])\n'+
      '        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],\n'+
      '            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],\n'+
      '            "imports":entry["imports"],"restoration":row["restoration"],\n'+
      '            "accepted_key":row["accepted_key"],"acceptance_kind":row["acceptance_kind"]}\n'+
      '    assert canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old\n'+
      '    assert len(old)==94 and set(old)==set(EXPECTED_OLD_MODULES)\n');
    body=replaceOne(body,'assert len(dependencies)==91 and set(dependencies)==set(EXPECTED_OLD_MODULES)',
      'assert len(dependencies)==94 and set(dependencies)==set(EXPECTED_OLD_MODULES)');
    body=replaceOne(body,'"provider_union_sha256":digest(HERE/"PROVIDER_UNION.json"),',
      '"base_provider_union_sha256":digest(HERE/"PROVIDER_UNION.json"),\n'+
      '            "provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),\n'+
      '            "existing_git_restorer_sha256":digest(HERE/"restore_received_git3.py"),\n'+
      '            "existing_git_plan_sha256":digest(HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json"),\n'+
      '            "existing_git_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT3_RESULT.json"),');
    body=replaceOne(body,'"old_module_count":91,"provider_union_count":91,"legacy_module_count":6,"legacy_graft_count":111,',
      '"old_module_count":94,"provider_union_count":94,"base_provider_union_count":91,"existing_git_provider_count":3,\n'+
      '            "legacy_module_count":6,"legacy_graft_count":111,');
    return replaceOne(body,'"source_object_files":182,','"source_object_files":188,');
  });
  block("NativeGate",body=>{
    body=replaceOne(body,'self.bound["old_module_count"]==self.bound["provider_union_count"]==91 and len(self.bound["dependencies"])==91',
      'self.bound["old_module_count"]==self.bound["provider_union_count"]==94 and len(self.bound["dependencies"])==94');
    body=replaceOne(body,'self.bound["source_object_files"]==182','self.bound["source_object_files"]==188');
    body=replaceOne(body,'        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION.json")\n',
      '        assert self.bound["base_provider_union_count"]==91 and self.bound["existing_git_provider_count"]==3\n'+
      '        assert self.bound["base_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION.json")\n'+
      '        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")\n'+
      '        assert self.bound["existing_git_restorer_sha256"]==digest(HERE/"restore_received_git3.py")\n'+
      '        assert self.bound["existing_git_plan_sha256"]==digest(HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json")\n');
    body=replaceOne(body,'        self.lean=self.bound["toolchain"]["lean"]["path"]\n',
      '        assert set(restored_result["providers"])==set(EXPECTED_BASE_MODULES)\n'+
      '        extra_path=EVIDENCE/"EXTRA_RECEIVED_GIT3_RESULT.json"\n'+
      '        assert self.bound["existing_git_result_sha256"]==digest(extra_path)\n'+
      '        extra_result=json.loads(extra_path.read_text())\n'+
      '        assert extra_result["status"]=="VERIFIED_RECEIVED_GIT3_DATA_ONLY"\n'+
      '        assert extra_result["base_provider_count"]==91 and extra_result["extra_provider_count"]==3\n'+
      '        assert extra_result["provider_count"]==94 and extra_result["source_object_files"]==6\n'+
      '        assert extra_result["original_artifact_requests"]==extra_result["accepted_proof_processes"]==extra_result["native_processes"]==extra_result["ref_mutations"]==0\n'+
      '        assert extra_result["canonical_keys_created"]==extra_result["trace_files_created"]==0\n'+
      '        assert set(extra_result["providers"])==set(EXPECTED_EXTRA_MODULES)\n'+
      '        for result in (restored_result,extra_result):\n'+
      '            for module,item in result["providers"].items():\n'+
      '                for role in ("source","object"):\n'+
      '                    assert item[role]==self.bound["dependencies"][module][role]\n'+
      '        self.lean=self.bound["toolchain"]["lean"]["path"]\n');
    body=replaceOne(body,'len(self.receipts)==27 and len(self.accepted)==9','len(self.receipts)==18 and len(self.accepted)==6');
    body=replaceOne(body,'"modules":self.accepted,"endpoint_count":9,"explicit_imported_types":9,','"modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6,');
    body=replaceOne(body,'"strict_compilations":9,"official_same_object_replays":9,"native_processes":27,','"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,');
    return replaceOne(body,'"old_source_object_files_unchanged":182,','"old_source_object_files_unchanged":188,');
  });
  wf("title","name: Verify nine source-only modules against 91 restored accepted providers","name: Verify six exterior modules against 94 restored accepted providers");
  wf("concurrency","group: p196-serotine134-nine-source-union91","group: p196-serotine95-six-source-union94");
  wf("preflight-label","name: Check nine reviewed modules, nine endpoints and 91 accepted providers","name: Check six reviewed modules, six endpoints and 94 accepted providers");
  wf("prepare-label","name: Restore 91 accepted Git-bound providers and original official runtime","name: Restore the verified 91-provider base, three accepted Git members and original official runtime");
  wf("native-label","name: Nine strict compiles, official same-object replays and nine full-type imported audits","name: Six strict compiles, official same-object replays and six full-type imported audits");
  const oldPrefix=input.baseline.source_prefix;
  const prefixCount=workflow.split(oldPrefix).length-1;
  const oldLines=workflow.split("\n"),newLines=oldLines.map(line=>line.replaceAll(oldPrefix,prefix).replaceAll("prepare_nine_union91_gate.py",controllerName));
  const py=newLines.findIndex(x=>x.includes("python3 -m py_compile "));
  newLines[py]+=" "+prefix+"/restore_received_git3.py";
  wf("executable-paths-and-extra-restorer-syntax",workflow,newLines.join("\n"));
  files[controllerName]=controller;
  files[workflowName]=workflow;
  const beforeBlocks=R.blocks(input.baseline.controller),afterBlocks=R.blocks(controller);
  const changed=afterBlocks.list.filter(x=>beforeBlocks.list.find(y=>y.name===x.name)?.body!==x.body).map(x=>x.name);
  const unchanged=afterBlocks.list.filter(x=>beforeBlocks.list.find(y=>y.name===x.name)?.body===x.body).map(x=>x.name);
  const functionBindings={
    schema:"p196-six-runtime-function-bindings-v1",
    baseline_source_core:input.baseline.source_core,
    baseline_controller:H(input.baseline.controller),current_controller:H(controller),
    changed_controller_callables:changed,unchanged_controller_callables:unchanged,
    callables:afterBlocks.list.map(x=>({name:x.name,before:H(beforeBlocks.list.find(y=>y.name===x.name).body),after:H(x.body),changed:changed.includes(x.name)})),
    native_stage_body_unchanged:true,
    unchanged_restorers:["restore_original_members.py","restore_union91.py","restore_received_git3.py"],
    origin_cache_other_callables_unchanged:true,
    origin_cache_changed_callable:"ApiOriginCache",
    origin_cache_global_frames:input.reader_frames,
    measured_manifest_prefix_guard_corrected:true
  };
  files["FUNCTION_BINDINGS.json"]=J(functionBindings);
  files["CONTROL_DELTA.json"]=J({schema:"p196-six-runtime-control-delta-v1",
    baseline:input.baseline.source_core,actual_source_preparation:input.actual_parent.sha,
    controller_before:H(input.baseline.controller),controller_after:H(controller),
    workflow_before:H(input.baseline.workflow),workflow_after:H(workflow),
    frames,changed_callables:changed,unchanged_callables:unchanged,
    workflow_path_occurrences:prefixCount,
    source_audit_changes:0,accepted_provider_identity_changes:0,
    base91_assertions_preserved:true,completed_context94_only:true,
    native_stage_body_unchanged:true,original_checker_and_resource_guards_unchanged:true});
  const contract={schema:"p196-six-source-union94-review-contract-v1",
    required_report_schema:"p196-six-source-union94-control-review-v1",
    required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_identity_binding_pending:true,
    new_module_count:6,new_endpoint_count:6,old_module_count:94,new_native_stages:18,legacy_module_count:6,legacy_graft_count:111,
    target_descriptor_sha256:descriptor,
    required_literals:{source_api_reviews_preserved:true,source_audit_changed:false,received1912_binding_ready:true,
      historical_origin_cache_ready:true,historical_git_fetches:0,original_authority_preserved:true,
      base91_restoration_preserved:true,received_git3_ready:true,extra_provider_original_authority_preserved:true,
      source_review_schemas_exact:true,blockers:[],checks_failed:0},
    required_positive_fields:["checks_passed"],required_nonempty_fields:["reviewer"],
    roles:Object.fromEntries(Object.entries(roles).map(([role,n])=>[role,{path:prefix+"/"+n,...H(files[n])}])),
    freeze_fields:["status","source_commit","activation_base","root_control_review","independent_control_review"],
    controls_required:["root","independent"],distinct_reviewer_strings_required:true,current_approval:false,
    completed_eight_result:input.preceding.eight.acceptances,completed_receiving_retirement:input.preceding.receiving_retirement.sha,future_activation_base:null,
    review_requirements:[
      "Inspect all five changed whole controller blocks and the complete reversible global/workflow frames.",
      "Keep PROVIDER_UNION.json as the exact 91-provider base read by unchanged restore_union91.py.",
      "Bind PROVIDER_UNION94.json as the complete closure; append only the three verified extra provider rows after the exact 91/182 result.",
      "Check the exact old mapping field names and both result-to-context pin transports; require final 94/188 only after both restorers.",
      "Verify the unchanged received-Git3 program validates exact original acceptance, source/object, runtime/dependency identities and all three PASS stages without originals or proof processes.",
      "Bind exactly the two source-review schemas per immutable target, retaining all type, source, audit, axiom and zero-blocker checks.",
      "Verify six current exact source/audit/review pairs, six full endpoints, dependency order and all current exact mapped addresses.",
      "Preserve all old6/111 identities, 91 original provider rows, official checker, strict stage body, resources, token permissions and failure evidence.",
      "Require fresh Root and independent current control reports. Earlier NINE and EIGHT author findings are historical evidence, not current approval.",
      "Bind the actual completed EIGHT outcome, successful received-three custody and inactive retirement; activation and fresh current controls remain null until Root freezes."
    ],
    author_disclosure:{runtime_preparer:"Incoming",source_and_data_preparation:"Prior sealed SIX author packet",
      Root:"Input inspection and integration requirements only; no SIX code authored by Root",
      independent_review_required:true},
    source_preparation_origin:input.source_preparation.sha,data_snapshot_parent:input.actual_parent.sha,
    inactive_receiving_parent:input.preceding.receiving_retirement.sha};
  files["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
  files["RESTORATION_CONTRACT.json"]=J({schema:"p196-six-union94-restoration-contract-v1",status:"RECEIVED_ORIGINAL_GIT_CUSTODY_VERIFIED_RUNTIME_RESTORATION_PENDING",
    base_file:"PROVIDER_UNION.json",base_count:91,base_source_object_files:182,
    complete_file:"PROVIDER_UNION94.json",complete_count:94,complete_source_object_files:188,
    extra_restorer:"restore_received_git3.py",extra_result:"EXTRA_RECEIVED_GIT3_RESULT.json",
    extra_modules:extraModules,extra_source_object_files:6,
    order:["restore_original_imports","restore_original_members.restore","restore_union91.restore","verify base91/182","restore_received_git3.restore","append exact three old-map entries","verify complete94/188","restore official runtime","compile only six selected modules"],
    old_mapping_fields:["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"],
    original_endpoint_requests:0,accepted_proof_processes:0,provider_substitutions:0,legacy_modules:6,legacy_grafts:111,
    runtime_guards:contract.required_literals,
    provider_rows:union.providers.slice(91),
    base_result_pin_path:"union91-restoration/RESTORATION_RESULT.json",
    extra_result_pin_path:"EXTRA_RECEIVED_GIT3_RESULT.json"});
  files["RESTORATION_DELTA.json"]=J({schema:"p196-six-union94-restoration-delta-v1",
    unchanged_programs:Object.fromEntries(["restore_original_members.py","restore_union91.py","restore_received_git3.py"].map(n=>[n,H(files[n])])),
    origin_cache_adapter:{current:H(files["git_origin_cache.py"]),frames:input.reader_frames,only_declared_three_frames_changed:true},
    unchanged_base_provider_union:H(files["PROVIDER_UNION.json"]),
    complete_provider_union:H(files["PROVIDER_UNION94.json"]),
    preserved_base_rows:91,extra_rows:union.providers.slice(91),only_new_invocation:"restore_received_git3.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)",
    no_old_guard_changed:true,no_opaque_or_original_acquisition:true,native_executions:0});
  files["READINESS.json"]=J({schema:"p196-six-runtime-readiness-v1",status:"PREPARED_INACTIVE_RUNTIME_SOURCE_COMPLETE_PENDING_CONTROLS",
    source_preparation:input.source_preparation.sha,data_snapshot:input.actual_parent.sha,source_commit:null,source_identity_binding_pending:true,
    selected_modules:modules,full_endpoints:6,new_native_stages:18,providers:94,
    existing_base91_ready:true,extra3_runtime_source_ready:true,extra3_production_intake_performed:true,
    extra3_intake_owner:"Root-owned reviewed receiver",extra3_intake_performed_by_preparer:false,extra3_runtime_restoration_performed:false,
    source_api_reviews_complete:true,source_audit_changes:0,
    accepted_eight_result:input.preceding.eight.acceptances,retirement_commit:input.preceding.receiving_retirement.sha,
    actual_received_carrier_final:input.preceding.carrier_final,activation_base:null,current_root_control:null,current_independent_control:null,
    source_cache_snapshot:JSON.parse(files["ORIGIN_CACHE_BINDING.json"]).snapshot_commit,
    blockers:["Current runtime source needs fresh Root and independent control reviews before freeze."],
    python_executions:0,lean_executions:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0,
    qualification:"Complete executable source preparation using actual received original Git custody; no native or runtime-restoration result is claimed."});
  files["CHECKPOINT.md"]="# Inactive SIX runtime source preparation\n\nExactly six previously reviewed source/audit pairs, six full endpoints, and 18 new native stages are selected. The complete accepted dependency context contains 94 providers: the unchanged 91-provider base followed by exactly TenEightFourObstruction, TenSeventeenThirteenObstruction and OneNineTwelveOffDiagonalIncomingProfile.\n\nPROVIDER_UNION.json remains the exact 91-provider file. The unchanged base restorer must return VERIFIED with 91 providers and 182 source/object files before the unchanged received-Git3 restorer can run. The controller appends the three verified rows using the original eight-field mapping, preserves all 91 earlier rows, and only then asserts 94 providers and 188 source/object files.\n\nBoth original restoration programs, the prepared extra restorer, official checker, strict native stage body and resource guards are unchanged. The source-review schema is fixed per target to one of the two already published schemas. Existing cache bindings preserve all historical authority and do not assume the old commits are locally available.\n\nThe preceding EIGHT outcome and successful received-three custody are actual and bound. The runtime publication inherits the actual inactive receiving retirement through its DATA child. Current controls and activation remain null. No Python, Lean, original endpoint, binary payload or ref operation was performed by this preparation. Root owns later controls and activation.\n";
  return {files,frames,roles,controlFiles,executableFiles,descriptor,functionBindings};
}
