function validatePrepared33Revision(input,H) {
  const checks=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const cur=input.current,old=input.baseline;
  const plan=JSON.parse(cur["target_plan.json"]),before=JSON.parse(old["target_plan.json"]);
  const select=JSON.parse(cur["source_selection.json"]),oldSelect=JSON.parse(old["source_selection.json"]);
  const scope=JSON.parse(cur["scope_and_failure_retention.json"]),oldScope=JSON.parse(old["scope_and_failure_retention.json"]);
  const cm=JSON.parse(cur["controls_manifest.json"]),oldCm=JSON.parse(old["controls_manifest.json"]);
  const target=plan.targets.at(-1),source=cur[target.source_file];
  const inspect=H.inspectLeanSource(source);
  const cap=JSON.parse(cur[target.source_review.path]);
  const auth=JSON.parse(cur[target.source_review.root_authentication.path]);
  const metaByRel=new Map(input.baselineFiles.map(r=>[r.path.split("/native621_prepared32/")[1],r]));
  const ctrlPrefix="native621-k7-same-c-runtime-controls-20261223/";
  const currentPin=p=>{
    if(Object.hasOwn(cur,p)) return {bytes:H.utf8(cur[p]).length,sha256:H.sha256(cur[p]),git_blob:H.gitBlobOfText(cur[p])};
    const r=metaByRel.get(ctrlPrefix+p);
    return r?{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}:null;
  };
  check("scope/exact33",plan.targets.length===33&&select.target_count===33&&scope.new_targets===33);
  check("scope/unique33",new Set(plan.targets.map(t=>t.module)).size===33);
  check("scope/exact127",plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===127&&select.expected_audits===127&&scope.expected_audits===127);
  check("scope/exact430343",plan.targets.reduce((s,t)=>s+t.source_bytes,0)===430343&&select.source_bytes===430343&&scope.new_source_bytes===430343);
  check("scope/only12517Added",430343-before.targets.reduce((s,t)=>s+t.source_bytes,0)===12517);
  check("scope/onlyEightAuditsAdded",127-before.targets.reduce((s,t)=>s+t.expected_audits.length,0)===8);
  check("scope/same620",plan.accepted_catalog_unchanged===620&&select.current_accepted_count===620&&scope.current_accepted_count===620);
  check("scope/same285",select.accepted_input_count===285&&scope.accepted_inputs===285&&input.closure.accepted_count===285);
  check("scope/exactBaselinePrefix",eq(plan.targets.slice(0,32),before.targets));
  check("scope/selectionPrefix",eq(select.ordered_targets.slice(0,32),oldSelect.ordered_targets));
  for(let i=0;i<32;i++){
    check("prefix/plan/"+(i+1),eq(plan.targets[i],before.targets[i]));
    check("prefix/selection/"+(i+1),eq(select.ordered_targets[i],oldSelect.ordered_targets[i]));
    const p=currentPin(plan.targets[i].source_file);
    check("prefix/source/"+(i+1),p&&p.sha256===plan.targets[i].source_sha256&&p.bytes===plan.targets[i].source_bytes&&p.git_blob===plan.targets[i].source_git_blob);
  }
  check("target33/name",target.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveExclusion");
  check("target33/sourceBytes",H.utf8(source).length===12517);
  check("target33/sourceSHA",H.sha256(source)==="b8479090b9adda5017fce1e66aff4eec8a505fcc80bdedbf8463d4c400330af3");
  check("target33/sourceGit",H.gitBlobOfText(source)==="9616a25848f2900478b5349f345c7f0e4c0d431a");
  check("target33/soleImport",eq(inspect.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveZeroCarry"]));
  check("target33/parentIs32",target.direct_imports.length===1&&target.direct_imports[0]===before.targets.at(-1).module);
  check("target33/exactAuditNames",eq(inspect.audits,target.expected_audits));
  check("target33/eightAudits",inspect.audits.length===8);
  check("target33/nineBodies",target.theorem_body_count===9&&auth.source.new_bodies===9);
  check("target33/autoImplicitFalse",source.includes("set_option autoImplicit false"));
  check("target33/heartbeat4000000",source.includes("set_option maxHeartbeats 4000000"));
  check("target33/selection",select.final_target===target.module&&select.ordered_targets.at(-1).position===33&&select.ordered_targets.at(-1).source_sha256===target.source_sha256);
  check("target33/sourceReviewBytes",H.utf8(cur[target.source_review.path]).length===10650&&target.source_review.bytes===10650);
  check("target33/sourceReviewSHA",H.sha256(cur[target.source_review.path])==="2eda619b4a1b240c3eae1eb2f283cf53ec7bebd10c1e3c01b417f049e372bce6");
  check("target33/sourceReviewGit",H.gitBlobOfText(cur[target.source_review.path])===target.source_review.git_blob);
  check("target33/cap366",cap.validation.total_independent_checks===366&&cap.validation.all_pass===true);
  check("target33/noPeerCorrection",cap.validation.source_corrections.length===0&&cap.validation.source_or_math_objections.length===0);
  check("target33/root37",auth.root_authentication_checks===37&&auth.checks.length===37&&auth.checks.every(x=>x.pass===true));
  check("target33/rootSourceExact",auth.source.sha256===target.source_sha256&&auth.source.bytes===target.source_bytes&&auth.source.git_blob===target.source_git_blob);
  check("target33/rootReportExact",auth.report.sha256===target.source_review.sha256&&auth.report.git_blob===target.source_review.git_blob);
  check("target33/rootAdoptionSHA",H.sha256(cur[target.source_review.root_authentication.path])===target.source_review.root_authentication.sha256);
  check("target33/rootAdoptionGit",H.gitBlobOfText(cur[target.source_review.root_authentication.path])===target.source_review.root_authentication.git_blob);
  check("target33/computedNotCreated",target.source_review.commit===null&&target.source_review.git_identity_state==="COMPUTED_NOT_CREATED"&&auth.source.git_identity_state==="COMPUTED_NOT_CREATED");
  check("target33/unpublished",target.source_review.publication_status==="UNPUBLISHED_DURING_GITHUB_API_RATE_LIMIT"&&auth.publication.author==="UNPUBLISHED"&&auth.publication.peer==="UNPUBLISHED");
  check("target33/nativePending",target.source_review.new_gate_native_status==="PENDING_FIRST_ORIGINAL"&&auth.source.native_status==="UNCOMPILED");
  for(const k of ["authority","providers","provider_catalog","runtime","resources","paths","acceptance","activation_branch","owner","accepted_catalog_unchanged"])
    check("plan/literal/"+k,eq(plan[k],before[k]));
  const b={...plan.builder},b0={...before.builder};
  delete b.invocation_count;delete b.invocation_scope;delete b0.invocation_count;delete b0.invocation_scope;
  check("plan/builderUnchangedExceptScope",eq(b,b0));
  check("plan/builder33",plan.builder.invocation_count===33);
  check("plan/noAcceptedRebuild",plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.accepted_compile_or_checker_targets.length===0);
  check("plan/rootOriginalIntake",plan.acceptance.root_original_intake_required===true&&plan.acceptance.automatic_catalog_append===false);
  for(const [k,v] of Object.entries(oldScope)) if(!["new_targets","expected_audits","new_source_bytes","scope_claim"].includes(k))
    check("scope/literal/"+k,eq(scope[k],v));
  check("closure/500Passed",input.closure.total===500&&input.closure.passed===500&&input.closure.failed===0&&input.closure.checks.every(x=>x.pass));
  check("closure/same285Order",eq(input.closure.accepted_modules,input.baselineClosure.accepted_modules));
  check("closure/only33New",input.closure.target_count===33&&input.closure.audit_count===127);
  check("closure/max620",input.closure.max_accepted_ordinal===620);
  check("closure/noRuntime",input.closure.compiler_calls===0&&input.closure.checker_calls===0&&input.closure.accepted_rebuilds===0&&input.closure.provider_calls===0&&input.closure.original_acquisitions===0&&input.closure.ref_actions===0);
  const delta=JSON.parse(cur["control_delta.json"]);
  check("delta/tenScopedChanges",delta.changed_files.length===10);
  for(const row of delta.changed_files){
    let forward=old[row.after_path], inverse=cur[row.after_path];
    check("delta/beforePin/"+row.after_path,H.sha256(forward)===row.before_sha256&&H.utf8(forward).length===row.before_bytes);
    check("delta/afterPin/"+row.after_path,H.sha256(inverse)===row.after_sha256&&H.utf8(inverse).length===row.after_bytes);
    for(const [i,e] of row.edits.entries()){
      check("delta/forwardCount/"+row.after_path+"/"+i,forward.split(e.before).length-1===e.occurrences);
      forward=forward.split(e.before).join(e.after);
    }
    for(const [i,e] of row.edits.slice().reverse().entries()){
      check("delta/inverseCount/"+row.after_path+"/"+i,inverse.split(e.after).length-1===e.occurrences);
      inverse=inverse.split(e.after).join(e.before);
    }
    check("delta/forwardExact/"+row.after_path,forward===cur[row.after_path]);
    check("delta/inverseExact/"+row.after_path,inverse===old[row.after_path]);
  }
  check("delta/CRC32Range",cur["run_new_targets.py"].split("2**32").length-1===2&&!cur["run_new_targets.py"].includes("2**33"));
  check("delta/harnessTwelve",delta.changed_files.find(x=>x.after_path==="run_new_targets.py").edits.length===12);
  check("delta/runtimePlanOnly",delta.changed_files.find(x=>x.after_path==="restore_runtime36.py").edits.length===1&&delta.changed_files.find(x=>x.after_path==="restore_runtime36.py").edits[0].label==="plan_pin");
  check("delta/workflowOnlyTwo",delta.changed_files.find(x=>x.after_path==="workflow.yml.txt").edits.length===2);
  check("delta/dataOnlyFour",delta.changed_files.find(x=>x.after_path==="validate_data.js").edits.length===4);
  check("delta/provider26Unchanged",input.baselineFiles.filter(x=>x.path.includes("/original616-selected285-byte-provider-20261223/")).length===26&&!Object.keys(cur).some(x=>x.includes("copy_original616")||x.startsWith("original616-selected")));
  for(const f of ["accepted285_closure.json","provider_catalog.json","provider_inputs/original616.json","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json","core620.json"])
    check("delta/noReplacement/"+f,!Object.hasOwn(cur,f));
  check("manifest/49Inputs",cm.files.length===49&&oldCm.files.length===48);
  check("manifest/orderPrefix",eq(cm.files.slice(0,48).map(x=>x.path),oldCm.files.map(x=>x.path)));
  check("manifest/newSourceLast",cm.files.at(-1).path===target.source_file);
  check("manifest/pythonAstListLiteral",eq(cm.python_asts,oldCm.python_asts));
  check("manifest/providerInputListLiteral",eq(cm.provider_input_manifests,oldCm.provider_input_manifests));
  for(const row of cm.files){
    const pin=currentPin(row.path);
    check("manifest/binding/"+row.path,!!pin&&pin.sha256===row.sha256&&pin.bytes===row.bytes);
  }
  check("pins/harnessPlan",cur["run_new_targets.py"].includes('PLAN_SHA = "'+H.sha256(cur["target_plan.json"])+'"'));
  check("pins/runtimePlan",cur["restore_runtime36.py"].includes('PLAN_SHA = "'+H.sha256(cur["target_plan.json"])+'"'));
  check("pins/workflowManifest",cur["workflow.yml.txt"].includes("--manifest-sha "+H.sha256(cur["controls_manifest.json"])));
  check("pins/baselineReview",H.sha256(cur["adopted_peers/prepared32_tail_control_review.json"])==="b6264c5c5af0a7fd0c2e20af61dba6e275b5dd22e69ceb3319c5a3e6ec35873f");
  check("pins/baselineBinding",H.sha256(cur["adopted_bindings/prepared32_tail_local_binding.json"])==="c518df063df283e2e28f6c0a0fa8d82870a005af7af53a467a4a5b513785e699");
  check("pins/prospective33",H.sha256(cur["history/prepared32/PROSPECTIVE33_DEPENDENCIES.json"])==="e1ffab30a2d9c7c15f6ce43858e92db3e6df9c9bedd67a7e4489364a5ecd52db");
  check("gate/finalCandidatePending",plan.scope_revision.final_candidate_and58_trigger_authentication==="PENDING_ROOT_ONLY"&&plan.status==="INACTIVE_FIXED33_ROOT_SCOPE_SELECTED_FINAL_CANDIDATE_PENDING");
  check("gate/localMemoryNotRelaxed",eq(plan.resources,before.resources)&&cur["README.md"].includes("memory"));
  check("gate/noNewSourceRewrite",target.source_sha256===input.prospective.source.sha256&&target.source_bytes===input.prospective.source.bytes);
  check("gate/rootIndependentDeltaReview",delta.status==="LOCAL_INACTIVE_ROOT_REVIEW_REQUIRED");
  return {schema:"p196-native621-fixed33-metadata-delta-validation/v1",status:checks.every(x=>x.pass)?"PASS_METADATA_ONLY":"FAIL_METADATA_ONLY",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:{targets:33,audits:127,source_bytes:430343,accepted620_pairs:285},project_execution:0,payload_calls:0,compiler_calls:0,checker_calls:0,git_calls:0,ref_actions:0};
}
