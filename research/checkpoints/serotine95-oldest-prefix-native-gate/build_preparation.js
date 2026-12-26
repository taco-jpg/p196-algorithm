function buildOldestGate(input) {
 const {baselineController,baselineWorkflow,prefix,activeBranch,scope,projectText,inventoryText,graftsText,intakeText,pin}=input;
 const edits=[]; let c=baselineController;
 function edit(before,after,label){const start=c.indexOf(before);if(start<0)throw Error("Missing controller site "+label);if(c.indexOf(before,start+before.length)>=0)throw Error("Nonunique controller site "+label);edits.push({label,start,before,after});c=c.slice(0,start)+after+c.slice(start+before.length);}
 function many(before,after,label){let count=0;while(c.includes(before)){const start=c.indexOf(before);edits.push({label:label+"["+count+"]",start,before,after});c=c.slice(0,start)+after+c.slice(start+before.length);count++;if(count>100)throw Error("Substitution loop "+label);}if(!count)throw Error("Missing controller family "+label);}
 function region(name){const m=new RegExp("^(?:def|class) "+name+"\\b","m").exec(c);if(!m)throw Error("Missing region "+name);const rest=c.slice(m.index),next=/\n(?:def|class) /.exec(rest.slice(1));return next?rest.slice(0,next.index+1):rest;}
 const j=JSON.stringify;
 function sorted(x){return Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;}
 const descriptor=pin(j(sorted(scope.targets)).replace(/[\u007f-\uffff]/g,x=>"\\u"+x.charCodeAt(0).toString(16).padStart(4,"0"))).sha256;
 edit('"""Inactive fixed gate: FiniteSeparatedCopy and unbounded central family; two modules/two endpoints."""','"""Inactive fixed gate: OldestPrefix; one module/two endpoints/Foundation only."""',"module_header");
 many("research/checkpoints/serotine95-head749-filter-arithmetic3-gate",prefix,"packet_path");
 many("prepare_head749_filter_arithmetic_gate.py","prepare_oldest_prefix_gate.py","controller_name");
 many("research-serotine95-head749-filter-arithmetic.yml","research-serotine95-oldest-prefix.yml","workflow_name");
 many("r95-head749-filter-arithmetic","r95-oldest-prefix","work_evidence_log_names");
 many("serotine95-head749-filter-arithmetic","serotine95-oldest-prefix","artifact_names");
 many("research/serotine95-seven-history-pumping-native-20261224",activeBranch,"active_branch");
 edit('SEVEN_INTAKE=HERE/"SEVEN_ANCESTOR_INTAKE.json"\n',"","remove_seven_intake_constant");
 edit('SEVEN="P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"\n',"","remove_seven_module_constant");
 const oldMods=c.slice(c.indexOf("EXPECTED_MODULES=["),c.indexOf("EXPECTED_ENDPOINTS=["));
 edit(oldMods,"EXPECTED_MODULES="+j(scope.targets.map(t=>t.module),null,1)+"\n","selected_one_module");
 const oldEps=c.slice(c.indexOf("EXPECTED_ENDPOINTS=["),c.indexOf("EXPECTED_OLD_MODULES="));
 edit(oldEps,"EXPECTED_ENDPOINTS="+j(scope.targets.flatMap(t=>t.endpoints),null,1)+"\n","selected_two_endpoints");
 edit("EXPECTED_OLD_MODULES=[FOUNDATION,SEVEN]","EXPECTED_OLD_MODULES=[FOUNDATION]","selected_foundation_only");
 edit('ADAPTER_SHA="56e9c4d945ad6d8f52d4145c9a2effc0912ccf1efca0ea2edf0a4c55a03782e4"\nADAPTER_BYTES=42792\n',"","remove_seven_adapter_constants");
 const descriptorLine=c.match(/^TARGET_DESCRIPTOR_SHA=.*$/m)[0];edit(descriptorLine,'TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"target_descriptor_digest");
 const pins={"PROJECT_CLOSURE.json":pin(projectText),"FULL_TYPE_INVENTORY.json":pin(inventoryText),"ORIGINAL_GIT_BINDINGS.json":pin(graftsText),"INTAKE.json":pin(intakeText)};
 for(const v of Object.values(pins))delete v.git_blob;
 const oldPins=c.slice(c.indexOf("INPUT_PINS="),c.indexOf("CONTROL_PATHS="));
 edit(oldPins,"INPUT_PINS="+j(pins,null,1)+"\n","fixed_input_pins");
 const controls=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json","original_provider.py","prepare_oldest_prefix_gate.py","research-serotine95-oldest-prefix.yml.txt","reviews/OldestPrefix.COMBINED_REVIEW.json","CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","READINESS.json","CONTROL_REVIEW_CONTRACT.json","CHECKPOINT.md"];
 const execInputs=controls.filter(x=>!["scope.json","CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","READINESS.json","CONTROL_REVIEW_CONTRACT.json","CHECKPOINT.md"].includes(x));
 const oldLists=c.slice(c.indexOf("CONTROL_FILES=["),c.indexOf("FREEZE_FIELDS="));
 edit(oldLists,"CONTROL_FILES="+j(controls,null,1)+"\nEXECUTABLE_INPUT_FILES="+j(execInputs,null,1)+"\n","closed_control_file_lists");
 many("p196-r134-finite-copy-unbounded-family-fixed-two-scope-v1","p196-r126-oldest-prefix-fixed-one-scope-v1","scope_schema");
 many("p196-r134-finite-copy-unbounded-family-control-review-v1","p196-r126-oldest-prefix-control-review-v1","control_schema");
 many("p196-r134-finite-copy-unbounded-family-project-closure-v1","p196-r126-oldest-prefix-project-closure-v1","project_schema");
 many("p196-r134-finite-copy-original-git-bindings-v1","p196-r126-oldest-prefix-original-git-bindings-v1","graft_schema");
 many('["new_module_count"]==2','["new_module_count"]==1',"new_module_count");
 many('["old_module_count"]==2','["old_module_count"]==1',"old_module_count");
 many('["new_native_stages"]==6','["new_native_stages"]==3',"new_stage_count");
 edit('        assert scope["seven_ancestor_original_bytes_ready"] is True, "BLOCKED: accepted SevenAncestor original intake is pending"\n',"","remove_seven_ready_guard");
 edit('"BLOCKED: fixed finite-copy/family scope is not frozen"','"BLOCKED: fixed oldest-prefix scope is not frozen"',"scope_guard_label");
 edit('        "adapter":"restore_seven_ancestor_original.py",\n','        "original_provider":"original_provider.py",\n',"review_role_original_provider");
 edit('        "seven_intake_slot":"SEVEN_ANCESTOR_INTAKE.json",\n',"","remove_seven_review_role");
 many('    check(HERE/"restore_seven_ancestor_original.py",ADAPTER_SHA,ADAPTER_BYTES)\n',"","remove_seven_adapter_check");
 edit('    seven_reader_module().validated_specs(scope)\n',"","remove_seven_spec_validation");
 edit('        assert index in (0,1)','        assert index==0',"only_target_zero_source_review");
 many('        "seven_ancestor_intake_sha256":digest(SEVEN_INTAKE),"adapter_sha256":ADAPTER_SHA,\n',"","remove_seven_preflight_receipt_fields");
 edit(region("seven_reader_module"),"","remove_seven_loader");
 const prepStart='    adapter=seven_reader_module()';
 const prepEnd='    provider=provider_module()';
 const extra=c.slice(c.indexOf(prepStart),c.indexOf(prepEnd,c.indexOf(prepStart)));
 edit(extra,'    assert set(old)==set(EXPECTED_OLD_MODULES)\n',"remove_seven_restoration_keep_exact_foundation");
 edit('assert len(dependencies)==2 and set(dependencies)==set(EXPECTED_OLD_MODULES)','assert len(dependencies)==1 and set(dependencies)==set(EXPECTED_OLD_MODULES)',"one_restored_dependency");
 edit('            "project_closure_sha256":digest(PROJECT),"seven_ancestor_intake_sha256":digest(SEVEN_INTAKE),\n            "adapter_sha256":ADAPTER_SHA,"original_input_provenance":project["old_modules"],','            "project_closure_sha256":digest(PROJECT),"original_input_provenance":project["old_modules"],',"foundation_context_provenance_only");
 edit('            "old_module_count":2,"old_builds":0,"old_replays":0,"new_tool_builds":0,','            "old_module_count":1,"old_builds":0,"old_replays":0,"new_tool_builds":0,',"receipt_one_old_module");
 edit('            "source_object_files":4,"lake_trace_synthesized":False,"ledger_written":False','            "source_object_files":2,"lake_trace_synthesized":False,"ledger_written":False',"receipt_two_old_files");
 edit('assert self.bound["old_module_count"]==1 and len(self.bound["dependencies"])==2','assert self.bound["old_module_count"]==1 and len(self.bound["dependencies"])==1',"native_one_dependency");
 edit('        assert self.bound["seven_ancestor_intake_sha256"]==digest(SEVEN_INTAKE) and self.bound["adapter_sha256"]==ADAPTER_SHA\n',"","remove_seven_native_context_guard");
 edit('assert len(self.receipts)==6 and len(self.accepted)==2','assert len(self.receipts)==3 and len(self.accepted)==1',"native_receipt_cardinality");
 edit('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6','"strict_compilations":1,"official_same_object_replays":1,"native_processes":3',"acceptance_stage_cardinality");
 edit('"old_source_object_files_unchanged":4','"old_source_object_files_unchanged":2',"acceptance_old_files_cardinality");
 edit('    for index in range(1,3):','    for index in range(1,2):',"collect_one_imported_audit");
 let w=baselineWorkflow;const we=[];
 function weEdit(before,after,label){const starts=[];let i=0;while((i=w.indexOf(before,i))>=0){starts.push(i);i+=before.length;}if(!starts.length)throw Error("Missing workflow site "+label);for(const start of [...starts].reverse()){we.push({label,start,before,after});w=w.slice(0,start)+after+w.slice(start+before.length);}}
 weEdit("Verify Serotine95 finite copy and unbounded central family","Verify Serotine95 oldest folded prefix obstruction","workflow_title");
 weEdit("research/serotine95-seven-history-pumping-native-20261224",activeBranch,"workflow_branch");
 weEdit("p196-serotine95-seven-history-pumping","p196-serotine95-oldest-prefix","workflow_concurrency");
 weEdit("Check two unchanged modules, two endpoints, genuine reviews and exact old receipts","Check one reviewed module, two endpoints and genuine Foundation provenance","workflow_preflight_label");
 weEdit("Restore Foundation and accepted SevenAncestor with exact original receipt provenance","Restore accepted Foundation and original official runtime","workflow_restore_label");
 weEdit("Two strict compilations, two official same-object replays, and two expanded type audits","One strict compile, official same-object replay and two-type imported audit","workflow_native_label");
 weEdit("research/checkpoints/serotine95-head749-filter-arithmetic3-gate",prefix,"workflow_packet_path");
 weEdit("prepare_head749_filter_arithmetic_gate.py","prepare_oldest_prefix_gate.py","workflow_controller");
 weEdit("r95-head749-filter-arithmetic","r95-oldest-prefix","workflow_work_names");
 weEdit("serotine95-head749-filter-arithmetic","serotine95-oldest-prefix","workflow_artifact_names");
 function inverse(after,patches){let s=after;for(const p of [...patches].reverse()){if(s.slice(p.start,p.start+p.after.length)!==p.after)throw Error("Inverse mismatch "+p.label);s=s.slice(0,p.start)+p.before+s.slice(p.start+p.after.length);}return s;}
 if(inverse(c,edits)!==baselineController||inverse(w,we)!==baselineWorkflow)throw Error("Full inverse mismatch");
 return {controller:c,workflow:w,controller_edits:edits,workflow_edits:we,target_descriptor_sha256:descriptor,input_pins:pins,control_files:controls,executable_input_files:execInputs};
}
