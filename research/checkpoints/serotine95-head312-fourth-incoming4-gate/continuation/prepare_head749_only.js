function buildHead749OnlyController(x,pin,utf8){
 let out=x.controller,workflow=x.workflow;const patches=[],workflow_patches=[];
 const replace=(before,after,label)=>{const i=out.indexOf(before);if(i<0||out.indexOf(before,i+1)>=0)throw Error("nonunique patch "+label);patches.push({label,sequential_offset:i,sequential_offset_utf8:utf8(out.slice(0,i)).length,old:before,new:after});out=out.slice(0,i)+after+out.slice(i+before.length);};
 const section=(start,end)=>{const i=out.indexOf(start),j=out.indexOf(end,i+start.length);if(i<0||j<0)throw Error(start);return out.slice(i,j);};
 const wp=(before,after,label)=>{const i=workflow.indexOf(before);if(i<0||workflow.indexOf(before,i+1)>=0)throw Error("workflow "+label);workflow_patches.push({label,sequential_offset:i,sequential_offset_utf8:utf8(workflow.slice(0,i)).length,old:before,new:after});workflow=workflow.slice(0,i)+after+workflow.slice(i+before.length);};
 replace('"""Inactive continuation: Head74 audit only, then Head749 compile/replay/audit; four new stages."""','"""Inactive Head749-only verification with ten restored originals and three new stages."""',"case description");
 replace(section("EXPECTED_MODULES=[","EXPECTED_ENDPOINTS="),"EXPECTED_MODULES="+JSON.stringify([x.target.module],null,1)+"\n","sole new module");
 replace(section("EXPECTED_ENDPOINTS=[","EXPECTED_OLD_MODULES="),"EXPECTED_ENDPOINTS="+JSON.stringify(x.target.endpoints,null,1)+"\n","sole new endpoint");
 replace(section("EXPECTED_OLD_MODULES=[","ALLOWED="),"EXPECTED_OLD_MODULES="+JSON.stringify(x.oldModules,null,1)+"\n","accepted Head74 is tenth old input");
 replace(out.match(/TARGET_DESCRIPTOR_SHA="[a-f0-9]{64}"/)[0],'TARGET_DESCRIPTOR_SHA="'+x.targetDescriptor+'"',"exact current target descriptor");
 replace(section("INPUT_PINS={","\nCONTROL_PATHS="),"INPUT_PINS="+JSON.stringify(x.inputPins,null,1),"exact metadata and appended composite adapter pins");
 replace(' "continuation/PREPARATION_MANIFEST.json"\n]', ' "continuation/PREPARATION_MANIFEST.json",\n "continuation/HEAD74_COMPOSITE_INTAKE.json",\n "continuation/HEAD749_ONLY_CONTROL_DELTA.json",\n "continuation/HEAD749_ONLY_FUNCTION_BINDINGS.json",\n "continuation/HEAD749_ONLY_AUTHOR_CHECKS.json",\n "continuation/HEAD749_ONLY_PREPARATION_MANIFEST.json"\n]',"collect genuine composite binding and current controls");
 replace(' "reviews/Head74AuditRepair.COMBINED_REVIEW.json")',' "reviews/Head74AuditRepair.COMBINED_REVIEW.json",\n "continuation/HEAD74_COMPOSITE_INTAKE.json")',"source snapshot binds genuine composite intake");
 const oldScope=section("\ndef load_scope(","\ndef review_bytes(");
 let s=oldScope.replace("p196-r95-head74-audit-head749-continuation-scope-v1","p196-r95-head749-only-composite-context-scope-v1")
 .replace('scope["new_module_count"]==2 and scope["new_endpoint_count"]==3','scope["new_module_count"]==1 and scope["new_endpoint_count"]==1')
 .replace('scope["old_module_count"]==9 and scope["new_native_stages"]==4','scope["old_module_count"]==10 and scope["new_native_stages"]==3')
 .replace("standalone-original-compile-replay-resumption-plus-new-module","standalone-original-composite-context-plus-new-module")
 .replace('scope["partial_object_count"]==1','scope["partial_object_count"]==0 and scope["old_composite_module_count"]==1')
 .replace('scope["imported_audit_processes"]==2','scope["imported_audit_processes"]==1')
 .replace('{"module":EXPECTED_MODULES[0],"stages":["audit"]},\n        {"module":EXPECTED_MODULES[1],"stages":["compile","replay","audit"]}','{"module":EXPECTED_MODULES[0],"stages":["compile","replay","audit"]}')
 .replace('    for key in ("old_builds",','    assert scope["composite_audit_run_id"]==51821057275\n    assert scope["composite_audit_head"]=="04136fe07f83ae13b013f92237f71671a257a3fa"\n    for key in ("old_builds",')
 .replace('        assert scope["original_progress_ready"] is True,','        assert scope["head74_composite_ready"] is True, "BLOCKED: composite Head74 custody is pending"\n        assert scope["original_progress_ready"] is True,');
 replace(oldScope,s,"fixed one-new/ten-old schedule and genuine composite readiness");
 const oldReview=section("\ndef bind_control_review(","\ndef preflight(");
 let review=oldReview.replace("p196-r95-head74-head749-continuation-control-review-v1","p196-r95-head749-only-composite-control-review-v1")
 .replace('review["new_module_count"]==2 and review["new_endpoint_count"]==3','review["new_module_count"]==1 and review["new_endpoint_count"]==1')
 .replace('review["old_module_count"]==9 and review["new_native_stages"]==4','review["old_module_count"]==10 and review["new_native_stages"]==3')
 .replace('    assert review["source_api_reviews_preserved"] is True and review["source_bytes_changed"] is False\n    assert review["audit_namespace_repair_only"] is True\n    assert review["original_compile_replay_preserved"] is True','    assert review["source_api_reviews_preserved"] is True and review["target_sources_copied_verbatim"] is True\n    assert review["head74_composite_acceptance_preserved"] is True\n    assert review["original_compile_replay_preserved"] is True\n    assert review["accepted_head74_native_calls"]==0');
 replace(oldReview,review,"truthful fixed Head749-only review contract");
 replace('assert project["schema"]=="p196-r95-head74-head749-continuation-project-closure-v1"','assert project["schema"]=="p196-r95-head749-only-composite-project-closure-v1"',"current project schema");
 replace('assert project["old_module_count"]==9 and project["new_module_count"]==2','assert project["old_module_count"]==10 and project["new_module_count"]==1',"project module counts");
 replace('assert project["new_endpoint_count"]==3 and project["new_native_stages"]==4','assert project["new_endpoint_count"]==1 and project["new_native_stages"]==3',"project endpoint and stage counts");
 replace('"old_modules":EXPECTED_OLD_MODULES,"source_edits":0,"audit_namespace_delta_bytes":27','"old_modules":EXPECTED_OLD_MODULES,"source_edits":0,"audit_namespace_delta_bytes":0,\n        "reviewed_head749_private_proof_removed_bytes":5,"accepted_head74_native_calls":0',"truthful current preflight metadata");
 const oldPrepare=section("\ndef prepare():","\ndef native_limits():");
 let prep=oldPrepare.replace('    additions,resumed=continuation.restore(HERE,CONTEXT,EVIDENCE,closure,old,contract,original_targets,progress,{','    composite_spec=json.loads((HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json").read_text())\n    additions,head74=continuation.restore_composite(HERE,CONTEXT,EVIDENCE,closure,old,contract,original_targets,progress,composite_spec,{')
 .replace('    assert resumed["module"]==EXPECTED_MODULES[0]\n    assert resumed["status"]=="ORIGINAL_COMPILE_REPLAY_PASS_AUDIT_NOT_ACCEPTED"\n    assert resumed["source"]=={"bytes":scope["targets"][0]["source_bytes"],"sha256":scope["targets"][0]["source_sha256"]}','    assert head74["module"]==EXPECTED_OLD_MODULES[-1]\n    assert head74["status"]=="RESTORED_ORIGINAL_COMPOSITE_ACCEPTED_MODULE"\n    assert head74["source"]=={"bytes":old[head74["module"]]["source_bytes"],"sha256":old[head74["module"]]["source_sha256"]}')
 .replace('assert len(dependencies)==9 and set(dependencies)==set(EXPECTED_OLD_MODULES)','assert len(dependencies)==10 and set(dependencies)==set(EXPECTED_OLD_MODULES)')
 .replace('            if index==1:\n                check(source.with_suffix(".olean"),resumed["object"]["sha256"],resumed["object"]["bytes"])\n            else:\n                assert not source.with_suffix(".olean").exists()','            assert not source.with_suffix(".olean").exists()')
 .replace('assert resumed["original_checker"]["sha256"]==toolchain["checker"]["sha256"]','assert head74["original_checker_sha256"]==toolchain["checker"]["sha256"]')
 .replace('"old_module_count":9,"old_builds":0,"old_replays":0,"new_tool_builds":0','"old_module_count":10,"old_builds":0,"old_replays":0,"new_tool_builds":0')
 .replace('"source_object_files":18,"partial_object_count":1,\n            "partial_progress":resumed,"partial_source_object_files":2,','"source_object_files":20,"partial_object_count":0,\n            "original_composite":head74,"old_composite_module_count":1,"partial_source_object_files":0,\n            "head74_composite_binding_sha256":digest(HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json"),');
 replace(oldPrepare,prep,"restore composite accepted Head74 with no audit resumption");
 const oldInit=section("    def __init__(self,scope):","    def sources(self):");
 let init=oldInit.replace('self.bound["old_module_count"]==9 and len(self.bound["dependencies"])==9','self.bound["old_module_count"]==10 and len(self.bound["dependencies"])==10');
 const part=init.slice(init.indexOf('        self.original=self.bound["partial_progress"]'),init.indexOf('        self.accepted={}'));
 init=init.replace(part,'        assert self.bound["head74_composite_binding_sha256"]==digest(HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json")\n        self.head74=self.bound["original_composite"]\n        assert self.head74["status"]=="RESTORED_ORIGINAL_COMPOSITE_ACCEPTED_MODULE"\n        assert self.head74["module"]==EXPECTED_OLD_MODULES[-1]\n        assert self.head74["object"]==self.bound["dependencies"][EXPECTED_OLD_MODULES[-1]]["object"]\n        assert self.head74["original_checker_sha256"]==self.bound["toolchain"]["checker"]["sha256"]\n        self.produced={}\n')
 .replace('module_path(EXPECTED_MODULES[1],".olean")','module_path(EXPECTED_MODULES[0],".olean")');
 replace(oldInit,init,"empty new-object state with all ten accepted dependencies");
 const oldExecute=section("    def execute(self):","\ndef execute():");
 let body=oldExecute.slice(oldExecute.indexOf('        target=self.scope["targets"][1]'));
 body=body.replace('        target=self.scope["targets"][1]','        target=self.scope["targets"][0]\n        current_head=git("rev-parse","HEAD").decode().strip()')
 .replaceAll('self.stage(2,','self.stage(1,')
 .replace('["01-audit","02-compile","02-replay","02-audit"]','["01-compile","01-replay","01-audit"]')
 .replace('len(self.accepted)==2','len(self.accepted)==1')
 .replace('standalone-original-compile-replay-resumption-plus-new-module','standalone-original-composite-context-plus-new-module')
 .replace('"endpoint_count":3,"explicit_imported_types":3','"endpoint_count":1,"explicit_imported_types":1')
 .replace('"imported_audit_processes":2','"imported_audit_processes":1')
 .replace('"native_processes":4,"resumed_original_compile_replay_stages":2,\n            "original_stage_provenance":origins[:2],"old_source_object_files_unchanged":18,\n            "resumed_source_object_files_unchanged":2,','"native_processes":3,"resumed_original_compile_replay_stages":0,\n            "restored_composite_module_count":1,"old_source_object_files_unchanged":20,\n            "resumed_source_object_files_unchanged":0,');
 replace(oldExecute,"    def execute(self):\n"+body,"only Head749 compile replay and audit; no accepted Head74 command");
 replace('    for index in range(1,3):','    for index in range(1,2):',"collect only the new target audit");
 wp("Verify Serotine95 Head74 audit and Head749 continuation","Verify Serotine95 Head749 with accepted Head74","workflow title");
 wp("Check original partial progress, two modules, three endpoints and exact reviews","Check one new module, composite accepted Head74 and exact reviews","workflow preflight label");
 wp("Restore nine original imports and the completed Head74 object with original receipts","Restore ten accepted original imports with the composite Head74 receipt","workflow restoration label");
 wp("One corrected Head74 audit then Head749 strict compile, official replay and imported audit","Head749 strict compile, official same-object replay and imported audit","workflow three-stage label");
 return {controller:out,workflow,patches,workflow_patches,controller_pin:pin(out),workflow_pin:pin(workflow)};
}
