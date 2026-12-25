function preparePhysical3(input,pin) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const prefix=input.prefix;
  const oldScope=JSON.parse(input.scope), oldManifest=JSON.parse(input.manifest);
  const oldAdditional=JSON.parse(input.additional), oldClosure=JSON.parse(input.closure);
  const oldInputs=JSON.parse(input.originalInputs), descriptor=JSON.parse(input.classifierDescriptor);
  const classifier=descriptor.expected.module;
  const targets=clone(oldScope.targets.slice(1));
  const first=targets[0];
  for(const role of ["source","audit"]) {
    const item=input.repaired[role];
    first[role+"_origin_commit"]=item.commit;
    first[role+"_origin_path"]=item.path;
    first[role+"_bytes"]=item.pin.bytes;
    first[role+"_sha256"]=item.pin.sha256;
    first[role+"_git_blob"]=item.pin.git_blob;
  }
  const sourceReview=JSON.parse(input.repaired.review.content);
  first.review={commit:input.repaired.review.commit,path:input.repaired.review.path,
    local_file:first.review.local_file,...input.repaired.review.pin,
    status:sourceReview.status,audit_field:"audit",format:"expanded-reviewed-commit"};
  const oldModules=[...oldScope.selected_old_modules,classifier];
  const modules=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
  const binding={commit:input.classifierDescriptorOrigin.commit,
    path:input.classifierDescriptorOrigin.path,
    local_file:"original_intake_descriptors/CLASSIFIER_INTAKE_BOUND.json",
    ...input.classifierDescriptorOrigin.pin};
  const additional=clone(oldAdditional);
  additional.schema="p196-r95-five-additional-original-standalone-inputs-v1";
  additional.modules.push(descriptor);
  additional.classifier_descriptor=binding;
  additional.classifier_reader_scope="Only the exact original accepted classifier descriptor is admitted by the fixed classifier_spec branch. The four historical descriptors and their existing reader guards remain unchanged.";
  const closure=clone(oldClosure);
  closure.schema="p196-r95-three-fourth-physical-eight-old-selected-context-v1";
  closure.old_modules=oldModules;
  closure.new_modules=modules;
  closure.new_endpoints=endpoints;
  closure.old_module_count=8;closure.new_module_count=3;closure.new_endpoint_count=3;
  closure.project_order=[...oldModules,...modules];
  closure.new_native_stages_when_frozen=9;
  closure.pending_target_objects_not_treated_as_old_accepted_imports=modules;
  closure.accepted_classifier_intake=binding;
  const originalInputs=clone(oldInputs);
  originalInputs.schema="p196-r95-three-fourth-physical-original-input-bindings-v1";
  originalInputs.status="EIGHT_ORIGINAL_ACCEPTED_PROVIDERS_BOUND_NO_NATIVE_REEXECUTION";
  originalInputs.selected_old_modules=oldModules;
  originalInputs.classifier_descriptor=binding;
  originalInputs.modules.push({
    module:classifier,descriptor_schema:descriptor.schema,
    status:"GENUINE_ORIGINAL_ACCEPTED_CLASSIFIER_FROM_FAILED_COHORT",
    run_id:descriptor.expected.run_id,source_commit:descriptor.expected.source_commit,
    source:descriptor.expected.source,object:descriptor.object,
    accepted_module:descriptor.accepted_module,archive:descriptor.archive,
    intake_review:descriptor.intake_review,original_cohort_status:descriptor.original_cohort_status,
    canonical_replay_key:descriptor.canonical_replay_key,standalone_trace:descriptor.standalone_trace,
    old_builds:0,old_replays:0
  });
  const scope=clone(oldScope);
  scope.status="UNFROZEN";
  scope.source_commit=input.sourceSnapshot||"UNBOUND";
  scope.source_snapshot_commit=input.sourceSnapshot||null;
  scope.activation_base=null;scope.root_control_review=null;scope.peer_control_review=null;
  scope.targets=targets;scope.selected_old_modules=oldModules;
  scope.new_module_count=3;scope.new_endpoint_count=3;scope.old_module_count=8;scope.new_native_stage_count=9;
  scope.additional_intakes_sha256=pin(json(additional)).sha256;
  scope.full_closure_sha256=pin(json(closure)).sha256;
  scope.classifier_descriptor_sha256=binding.sha256;
  const manifest=clone(oldManifest);
  manifest.schema="p196-r95-three-fourth-physical-fixed-source-manifest-v1";
  manifest.status="THREE_REVIEWED_PHYSICAL_TARGETS_ACCEPTED_CLASSIFIER_RESTORED_NATIVE_PENDING";
  manifest.targets=targets;manifest.new_modules=3;manifest.new_endpoints=3;manifest.old_modules=8;
  manifest.strict_native_stages=9;
  manifest.review_layout_accommodation="The repaired first physical source uses the existing expanded-reviewed-commit branch. Both later source/audit/review triples and both existing review parsers remain unchanged.";
  manifest.source_edit_scope={
    changed_source_count:1,changed_audit_count:0,
    repaired_physical_origin:first.source_origin_commit,
    repaired_physical_review:first.review,
    unchanged_later_targets:modules.slice(1),
    accepted_classifier_source_origin:descriptor.source_origin_distinction,
    classifier_new_native_actions:0,
    original_partial_acceptance:input.originalAcceptance
  };
  manifest.accepted_classifier_descriptor=binding;
  let controller=input.controller;
  const controllerPatches=[];
  function change(oldText,newText,reason) {
    const offset=controller.indexOf(oldText);
    if(offset<0||controller.indexOf(oldText,offset+1)>=0)throw Error("Nonunique controller edit: "+reason);
    controller=controller.slice(0,offset)+newText+controller.slice(offset+oldText.length);
    controllerPatches.push({offset,old:oldText,new:newText,reason});
  }
  change('"""Excluded symbolic classifier/physical union/physical13/physical11 4/4 gate; seven genuine old imports required."""',
    '"""Three physical targets: 3 modules, 3 endpoints, 9 strict stages; eight genuine original imports including the accepted classifier."""',"Truthful case label");
  change('SOURCE_PACKET_COMMIT="2a109f92de6b861ea19cf0088536d4d0affd924d"',
    'SOURCE_PACKET_COMMIT="'+(input.sourceSnapshot||"UNBOUND")+'"',"Exact actual source/review snapshot; unbound only during core publication");
  change("ADDITIONAL_MODULES=[SIX_SUPPORT,PAIR_ARITHMETIC,FIFTH_ARITHMETIC,FIFTH_PHYSICAL]",
    "ADDITIONAL_MODULES=[SIX_SUPPORT,PAIR_ARITHMETIC,FIFTH_ARITHMETIC,FIFTH_PHYSICAL,CLASSIFIER]",
    "Restore the accepted classifier after its genuine prerequisite");
  const oldModulesLine=controller.split("\n").find(l=>l.startsWith("EXPECTED_MODULES="));
  change(oldModulesLine,"EXPECTED_MODULES="+JSON.stringify(modules),"Exactly three new physical targets");
  const oldEndpointsLine=controller.split("\n").find(l=>l.startsWith("EXPECTED_ENDPOINTS="));
  change(oldEndpointsLine,"EXPECTED_ENDPOINTS="+JSON.stringify(endpoints),"Exactly three new physical endpoints");
  const constants='CLASSIFIER_DESCRIPTOR_BINDING=json.loads(r"""'+JSON.stringify(binding)+'""")\n'+
    'CLASSIFIER_EXPECTED=json.loads(r"""'+JSON.stringify(descriptor.expected)+'""")\n'+
    'CLASSIFIER_OBJECT=json.loads(r"""'+JSON.stringify(descriptor.expected_object)+'""")\n';
  change('ALIGNMENT_ENDPOINTS=[ALIGNMENT+".six_step_third_alignment",ALIGNMENT+".canonical_six_step_third_alignment"]\n',
    'ALIGNMENT_ENDPOINTS=[ALIGNMENT+".six_step_third_alignment",ALIGNMENT+".canonical_six_step_third_alignment"]\n'+constants,
    "Exact original classifier descriptor, expectation and object identity");
  change(' "ADDITIONAL_INTAKES.json",\n',' "ADDITIONAL_INTAKES.json",\n'+
    ' "original_intake_descriptors/CLASSIFIER_INTAKE_BOUND.json",\n'+
    ' "original-classifier-partial-intake-review.json",\n'+
    ' "PHYSICAL3_CONTROL_DELTA.json",\n'+
    ' "PHYSICAL3_PREPARATION_MANIFEST.json",\n'+
    ' "PHYSICAL3_SOURCE_API_BINDINGS.json",\n'+
    ' "PHYSICAL3_STATIC_CHECKS.json",\n',
    "Preserve the current classifier and control provenance in native evidence");
  change('assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==4',
    'assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==3',"Fixed new target counts");
  change('assert scope["old_module_count"]==7','assert scope["old_module_count"]==8',"Fixed old input count");
  change('"BLOCKED: four-module scope is not frozen"','"BLOCKED: three-physical-module scope is not frozen"',"Truthful inactive-scope message");
  const fixedReader=String.raw`def classifier_spec(scope):
    assert scope["classifier_descriptor_sha256"]==CLASSIFIER_DESCRIPTOR_BINDING["sha256"]
    spec=json.loads(bound_origin(CLASSIFIER_DESCRIPTOR_BINDING))
    assert spec["schema"]=="p196-original-standalone-module-intake-bound-v1"
    assert spec["expected"]==CLASSIFIER_EXPECTED
    assert spec["expected_object"]==CLASSIFIER_OBJECT
    assert spec["original_cohort_status"]=="FAILED"
    assert spec["cohort_receipt"] is None
    assert spec["standalone_trace"] is None and spec["canonical_replay_key"] is None
    for role in ("source","audit"):
        member=spec[role+"_member"]
        for field in ("bytes","sha256","git_blob"):
            assert member[field]==CLASSIFIER_EXPECTED[role][field]
    assert {"bytes":spec["object"]["bytes"],"sha256":spec["object"]["sha256"]}==CLASSIFIER_OBJECT
    assert spec["object"]["git_blob"]=="4ef61ef791b2820063a4be2af21c644f68d85eb1"
    assert CLASSIFIER_EXPECTED["imports"]==[SIX_SUPPORT]
    assert CLASSIFIER_EXPECTED["source_imports"]==["Std",SIX_SUPPORT]
    for name in ("archive","manifest","accepted_module","source_member","audit_member",
                 "object","dependency_context","run_identity","native_result","intake_review"):
        assert isinstance(spec[name],dict)
    for kind in ("stage_receipts","stage_logs","stage_started"):
        assert isinstance(spec[kind],list) and len(spec[kind])==3
    archive=spec["archive"]
    assert archive["format"]=="zip" and archive["bytes"]==38850129
    assert archive["sha256"]=="36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99"
    assert archive["git_blob"]=="d58eff923e8339d30bda21052b97fac2cf1bf1d0"
    review=json.loads(bound_origin(spec["intake_review"]))
    assert review["schema"]=="p196-independent-original-module-intake-v1"
    assert review["status"]=="PASS" and review["checks_failed"]==0 and review["blockers"]==[]
    assert review["unresolved_checker_or_evidence_failures"]==0
    assert review["original_run_id"]==51800149642 and review["original_job_id"]==160141239906
    assert review["original_attempt"]==1
    assert review["original_head"]==CLASSIFIER_EXPECTED["source_commit"]
    assert review["accepted_modules"]==[CLASSIFIER] and review["accepted_endpoint_count"]==1
    assert review["original_cohort_status"]=="FAILED" and review["whole_cohort_acceptance"] is None
    assert review["failed_module"]==UNION_PHYSICAL and review["failed_stage"]=="02-compile"
    assert review["failed_module_object"] is None
    assert review["unstarted_modules"]==EXPECTED_MODULES[1:]
    assert review["artifact"]["id"]==17855270025
    for field in ("bytes","sha256","git_blob"):
        assert review["artifact"][field]==archive[field]
    assert review["artifact"]["original_member_count"]==204
    assert review["artifact"]["original_manifest_pin_count"]==203
    assert review["consumer_contract"]["source_imports"]==CLASSIFIER_EXPECTED["source_imports"]
    assert review["consumer_contract"]["project_imports"]==CLASSIFIER_EXPECTED["imports"]
    assert spec["original_failure_preserved"]["module"]==UNION_PHYSICAL
    assert spec["original_failure_preserved"]["object"] is None
    assert [v["module"] for v in spec["original_unstarted_modules"]]==EXPECTED_MODULES[1:]
    assert all(v["object"] is None for v in spec["original_unstarted_modules"])
    bound_origin(archive)
    return spec

`;
  change("def additional_specs(scope):",fixedReader+"def additional_specs(scope):","Fixed authentic classifier-only reader branch");
  change('assert data["schema"]=="p196-r95-four-additional-original-standalone-inputs-v1"',
    'assert data["schema"]=="p196-r95-five-additional-original-standalone-inputs-v1"',"Five additional original descriptors");
  change('    for spec in data["modules"]:\n        assert spec["status"]',
    '    for spec in data["modules"]:\n        if spec["expected"]["module"]==CLASSIFIER:\n'+
    '            assert spec==classifier_spec(scope)\n            continue\n        assert spec["status"]',
    "Dispatch only the fixed classifier descriptor; retain all four historical guards");
  change("assert len(dependencies)==7","assert len(dependencies)==8","Restored dependency count");
  change('"old_module_count":7,"old_builds":0','"old_module_count":8,"old_builds":0',"Truthful dependency receipt count");
  change('"source_object_files":14,','"source_object_files":16,',"Truthful dependency receipt file count");
  change('assert self.bound["old_module_count"]==7 and len(self.bound["dependencies"])==7',
    'assert self.bound["old_module_count"]==8 and len(self.bound["dependencies"])==8',"NativeGate original dependency cardinality only");
  change('assert len(self.receipts)==12 and len(self.accepted)==4',
    'assert len(self.receipts)==9 and len(self.accepted)==3',"Exactly nine new stage receipts");
  change('"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,',
    '"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3,',"Truthful endpoint receipt counts");
  change('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,',
    '"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,',"Truthful new native process counts");
  change('"old_source_object_files_unchanged":14,','"old_source_object_files_unchanged":16,',"Truthful unchanged old-file count");
  change("for index in range(1,5):","for index in range(1,4):","Collect only the three selected imported audits");
  let workflow=input.workflow;
  const workflowPatches=[];
  function wchange(oldText,newText,reason){
    const offset=workflow.indexOf(oldText);
    if(offset<0||workflow.indexOf(oldText,offset+1)>=0)throw Error("Nonunique workflow edit: "+reason);
    workflow=workflow.slice(0,offset)+newText+workflow.slice(offset+oldText.length);
    workflowPatches.push({offset,old:oldText,new:newText,reason});
  }
  wchange("name: Verify Serotine95 fourth producers four standalone","name: Verify Serotine95 three fourth physical producers standalone","Truthful workflow label");
  wchange("Check four modules, four endpoints, authentic reviews and seven original imports","Check three modules, three endpoints, authentic reviews and eight original imports","Truthful preflight label");
  wchange("Restore seven genuine original accepted source and object pairs","Restore eight genuine original accepted source and object pairs","Truthful restoration label");
  wchange("Four strict compiles, four official same-object replays, and four expanded type audits","Three strict compiles, three official same-object replays, and three expanded type audits","Truthful native label");
  return {controller,workflow,controllerPatches,workflowPatches,scope,manifest,additional,closure,originalInputs,binding,targets,
    counts:{new_modules:3,new_endpoints:3,new_native_stages:9,old_modules:8,old_source_object_files:16},
    fixedReader,sourceSnapshotPending:!input.sourceSnapshot};
}
