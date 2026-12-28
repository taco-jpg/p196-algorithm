function sealNative657Outer(C,input,H,J,validate,buildRows,construct) {
 const f=C.files,prior=input.provisionalReport;
 f["validation/native657_final_binding_validator.js"]=input.validatorSource;
 f["author_evidence/native657_construct.js"]=input.constructionSource;
 const checked=validate(C,input.oldRows,input.provisional,input.reviewed,input.providerFiles,H,J);
 if(checked.failed.length)throw Error("Final semantic binding failed: "+J(checked.failed));
 f["author_evidence/native657_FINAL_BINDING_RESULTS.json"]=J(checked);
 const findings=JSON.parse(JSON.stringify(prior.execution_findings));
 const change=(n,text)=>{const r=findings.find(x=>x.id===n);if(!r)throw Error("Finding index");r.finding=text;};
 change(12,"Copy370 e299/a13e/a28d/0cf2/5ef8 is unchanged. The complete Env6844 independent peer, ten-part92-file transport, all91 payload bindings, all76 literal author files 和 Cap custody adoption are bound. The lost pre-reset10717 peer array is disclosed and not counted again.");
 change(13,"The corrected control wrapper contains an array of the same40 exact provider-input records 和 the two expected Python AST filenames. The internal provider author manifest remains path-keyed and byte-identical. The defective provisional shape, exact executed656 wrapper contract, complete275-check author successor and independent control review are preserved; no native failure is claimed.");
 change(28,"All1412 actual native656 control files are retained through complete old path/Git/size/SHA/mode rows. Every overwritten active file has an exact immutable history destination. The full inverse reconstructs all1412 original rows; all101 recovered provisional files also remain complete under their recorded path mapping.");
 change(29,"The pre-reset unsealed workflow-label and observer corrections remain disclosed. Seven unsealed documentary files and the11268 detailed result array were lost during shared runtime replacement; their actual durable reports/manifests survive. Separate1562 recovery custody checks, the275-check wrapper correction and this final binding gate are retained with distinct scopes.");
 change(30,"The original11268 author outcome is preserved in its actual report but its lost unsealed detailed array is not recounted. Current final metadata validation passes "+checked.checks+" checks with complete rows and a reproducible validator. Existing full source/API and function reviews are adopted without mathematical or native replay.");
 change(31,"The full provider peer and complete current-control successor peer are attached. Final plan, two PLAN_SHA substitutions, runtime manifest, workflow and complete predecessor preservation are bound. Root alone must adopt the final independent attachment gate, materialize and compare actual trees, activate the unique branch and acquire/intake its terminal original once.");
 const subjectNames=["target_plan.json","run_new_targets.py","restore_runtime36.py","validate_static.py","controls_manifest.json","workflow.template.yml.txt","provider_inputs/original656.json","provider_catalog.json"];
 const report={
  schema:"p196-native657-final-complete-author-report/v1",
  status:"INERT_FINAL_AUTHOR_COMPLETE_INDEPENDENT_FINAL_BINDING_ROOT_CANDIDATE_GATE_PENDING",
  author:"left_cap_formalization",independent_reviewer:"environment_recovery",
  base:prior.base,scope:prior.scope,actions:prior.actions,source_status:prior.source_status,
  current_subjects:Object.fromEntries(subjectNames.map(p=>[p,{path:p,...H.id(f[p])}])),
  source_peers:prior.source_peers,source_corrections:prior.source_corrections,
  provider_authority:{provider:C.plan.providers[0],independent_report_read_all12_functions_and29_findings:true,full92_peer_custody:input.providerPeer.custody},
  current_control_peer:C.plan.current_control_logic_review,
  previous_control_authority:prior.previous_control_authority,
  function_findings:prior.function_findings,complete_function_count:29,literal_predecessor_functions:22,complete_changed_functions:7,
  function_scope:"The29 complete function findings apply to the reviewed657 parameter successors. The wrapper correction changes no function body; final executables differ only in the two top-level PLAN_SHA constants.",
  execution_findings:findings,execution_finding_count:31,
  provider_wrapper_correction:{
   complete_author:input.wrapperAuthorIdentity,author_checks:275,
   input_rows:40,python_asts:["copy_original656_selected370.py","historical_inventory_downloader.py"],
   provider_manifest_unchanged:H.id(input.providerFiles["INPUT_MANIFEST.json"]),
   current_wrapper:H.id(f["provider_inputs/original656.json"]),
   all29_functions_unchanged:true,actual_native_failure:false,
   prior_provisional_boundary:"Preserved as failed preactivation input-interface history; source/body findings remain separately applicable."
  },
  preservation:{old_files:1412,old_actual_tree:"4dda70ac16a0354d57684a2b76f3548e3fa8f518",whole_inverse_file:"author_evidence/native656_WHOLE_PREDECESSOR_INVERSE.json",provisional101_mapping:"author_evidence/native657_PROVISIONAL_TO_FINAL.json",every_current_semantic_input_complete:true,immutable_old_metadata_may_use_actual_blob_routes:true},
  validation:{current_final_checks:checked.checks,current_final_passed:checked.passed,current_final_failed:0,result:{path:"author_evidence/native657_FINAL_BINDING_RESULTS.json",...H.id(f["author_evidence/native657_FINAL_BINDING_RESULTS.json"])},validator:{path:"validation/native657_final_binding_validator.js",...H.id(input.validatorSource)},recovery1562:prior.recovery,wrapper275_adopted_not_recounted:true,old11268_detailed_array:"LOST_UNSEALED_NOT_RECOUNTED",old_provider10505_and_independent6844_not_added_to_current_count:true},
  final_delta:{path:"author_evidence/native657_FINAL_DELTA.json",...H.id(f["author_evidence/native657_FINAL_DELTA.json"])},
  metadata_cycle_boundary:"Report excludes its own identity and the later global manifests. The global manifest excludes itself and BINDING; BINDING excludes itself. Complete construction and transport are external derived artifacts.",
  pending:["Independent final attachment/manifest/workflow/construction gate","Root actual candidate tree and inherited-trigger gate","Root unique branch activation and terminal once-only original intake"],
  candidate_activation_intake_owner:"Root"
 };
 f["author_evidence/native657_AUTHOR_REPORT.json"]=J(report);
 const allBefore=buildRows(input.oldRows,f,H);
 const manifestRows=allBefore.rows.filter(r=>!["MANIFEST.json","BINDING.json"].includes(r.path));
 const manifest={schema:"p196-native657-complete-control-preservation-manifest/v1",status:"INERT_ALL_CURRENT_TEXTS_AND_IMMUTABLE_HISTORY_BOUND",base:report.base,scope:report.scope,files:manifestRows,self_excluded:true,binding_excluded:true,old_file_count:1412,all_old_rows_preserved:true,complete_current_file_count_before_manifest_and_binding:Object.keys(f).length};
 f["MANIFEST.json"]=J(manifest);
 const rowsWithManifest=buildRows(input.oldRows,f,H).rows;
 const binding={schema:"p196-native657-complete-control-binding/v1",status:"INERT_ROOT_FINAL_GATE_REQUIRED",base:report.base,scope:report.scope,report:{path:"author_evidence/native657_AUTHOR_REPORT.json",...H.id(f["author_evidence/native657_AUTHOR_REPORT.json"])},manifest:{path:"MANIFEST.json",...H.id(f["MANIFEST.json"])},runtime_manifest:{path:"controls_manifest.json",...H.id(f["controls_manifest.json"])},primary_subjects:report.current_subjects,files:rowsWithManifest.filter(r=>r.path!=="BINDING.json"),self_excluded:true,provider_complete_author:input.providerAuthorIdentity,provider_full_independent_peer:input.providerPeer.transport,current_control_full_peer:input.controlPeer.transport,root_owns_tree_commit_ref_activation_original:true};
 f["BINDING.json"]=J(binding);
 const construction=construct(input.oldRows,f,input.providerFiles,H);
 return{files:f,report,manifest,binding,construction,semantic_validation:checked};
}