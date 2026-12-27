function deriveCopy339(I,H) {
  const J=x=>JSON.stringify(x,null,2)+"\n", clone=x=>JSON.parse(JSON.stringify(x));
  const must=(v,m)=>{if(!v)throw Error(m);};
  const C=I.core,A=I.intake,B=I.batch,F=I.baseline,artifacts=I.artifacts.artifacts;
  must(C.accepted_count===673&&C.pairs.length===673,"core cardinality");
  must(A.status==="PASS_TWO_ORIGINALS_FAILED_THIRD_RETAINED"&&A.accepted.length===2&&A.checks.every(x=>x.pass===true),"Root authority");
  must(A.new_accepted_count===673&&A.prior_accepted_count===671&&A.failed_position===3&&A.unattempted===19,"Root boundary");
  must(I.reconstruction.exact===true,"complete original source/input reconstruction");
  must(I.base.sha==="9cc6e532dcafb796ce0f658ef035b9c163963255"&&I.base.tree.sha==="a71547ad5bcde32ec16672a639db648bdb8ad02e","frozen base");
  const plan=JSON.parse(F["target_plan.json"]),catalog=JSON.parse(F["provider_catalog.json"]);
  must(plan.accepted_catalog_unchanged===671&&plan.targets.length===22,"original plan");
  must(I.small.plan_text===F["target_plan.json"]&&JSON.stringify(I.small.plan)===JSON.stringify(plan),"original plan literal");
  const prior=clone(catalog.providers.original641).sort((a,b)=>a.ordinal-b.ordinal);
  must(prior.length===337&&prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===261115540,"prior selection");
  must(artifacts.length===1&&artifacts[0].id===17963728668&&artifacts[0].size_in_bytes===1117023216&&artifacts[0].digest==="sha256:de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1","artifact");
  must(B.completed_targets.length===2&&B.active_target.position===3&&B.selected_accepted_pairs===337,"batch");
  const selected=prior.map(r=>{const x=clone(r);x.provenance="ORIGINAL642_SELECTED337_INPUT";x.original_location="p196_native642_original641_copy337/lean";for(const k of ["source","object"]){x[k].archive_suffix=x.original_location+"/"+x[k].relative;x[k].original_absolute_path="/home/runner/work/_temp/"+x[k].archive_suffix;x[k].full_archive_member=null;x[k].crc32=null;x[k].archive_mode=null;x[k].mode="0444";x[k].mode_semantics="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN";}return x;});
  for(let i=0;i<2;i++){
    const a=A.accepted[i],b=B.completed_targets[i],t=plan.targets[i],c=C.pairs[671+i];
    must(a.ordinal===672+i&&b.position===i+1&&a.module===b.module&&b.module===t.module&&t.module===c.module,"new identity");
    must(a.source_sha256===c.source_sha256&&a.object_sha256===c.object_sha256&&a.source_bytes===t.source_bytes&&a.object_bytes===b.object_bytes,"new bytes");
    must(JSON.stringify(a.imports)===JSON.stringify(c.imports)&&JSON.stringify(a.imports)===JSON.stringify(t.direct_imports),"new imports");
    const row={ordinal:a.ordinal,module:c.module,imports:clone(c.imports),source_sha256:c.source_sha256,object_sha256:c.object_sha256,original_location:"p196_native642_late_repeated_remaining/lean",provenance:"ORIGINAL642_ACCEPTED_SUCCESS_PREFIX"};
    for(const [k,ext] of [["source",".lean"],["object",".olean"]]){
      const relative=c.module.replaceAll(".","/")+ext;
      row[k]={relative,original_absolute_path:"/home/runner/work/_temp/"+row.original_location+"/"+relative,archive_suffix:row.original_location+"/"+relative,full_archive_member:null,crc32:null,archive_mode:null,bytes:a[k+"_bytes"],sha256:c[k+"_sha256"],mode:"0444",mode_semantics:"COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN"};
    }
    selected.push(row);
  }
  must(selected.length===339&&selected.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===265746537,"selection total");
  for(let i=0;i<selected.length;i++){const r=selected[i],c=C.pairs[r.ordinal-1];must(!i||selected[i-1].ordinal<r.ordinal,"order");for(const k of ["module","imports","source_sha256","object_sha256"])must(JSON.stringify(r[k])===JSON.stringify(c[k]),"current tuple "+r.module+" "+k);}
  must(JSON.stringify(selected.map(r=>r.module))===JSON.stringify(I.closure.pairs.map(r=>r.module)),"recursive closure");

  const acceptance={schema:"p196-original642-accepted673-provider-metadata-projection/v1",status:"ACCEPTED_EXACT_FIRST_TWO_ORIGINAL_MODULES_ONLY",previous_accepted_count:671,accepted_count:673,accepted_ordinals:[672,673],whole_batch_passed:false,whole_batch_acceptance:false,original_candidate:I.small.candidate,run:I.run.id,job:I.jobs.jobs[0].id,attempt:I.run.run_attempt,new_pairs:clone(C.pairs.slice(671)),successful_targets:clone(B.completed_targets),failed_target:{position:3,module:B.active_target.module,source_sha256:B.active_target.source_sha256,status:B.active_target.status,original:clone(B.active_target)},unattempted_targets:plan.targets.slice(3).map(x=>x.module),original_artifact:clone(artifacts[0]),accepted_prefix_unchanged:true,root_intake:{file:"root_authority/original642_root_intake.json",...H.id(I.intakeText)},projection_provenance:{authority_commit:I.base.sha,root_intake_git:H.id(I.intakeText).git_blob,full_published_validator_inputs_git:I.reconstruction.computed.git_blob,input_without_sources_git:I.smallPin.git_blob,reconstruction_git:I.reconstructionPin.git_blob,source:"Exact published Root96 intake plus its full retained source/input reconstruction and original642 result projection. Provider-schema projection only; no new intake or proof assessment.",projection_author:"environment_recovery",proof_reassessment:false,original_endpoint_access:false}};
  const files={};
  files["historical_inventory_downloader.py"]=I.old["historical_inventory_downloader.py"];
  files["history/copy_original641_selected337.py"]=I.old["copy_original641_selected337.py"];
  files["history/copy641_spec.json"]=I.old["copy641_spec.json"];
  files["history/core671.json"]=F["core671.json"];
  files["original642_target_plan.json"]=F["target_plan.json"];
  files["original642_provider_catalog.json"]=F["provider_catalog.json"];
  files["prior_selected337_pairs.json"]=J(prior);
  files["evidence/original_workflow.yml.txt"]=F["workflow.template.yml.txt"];
  files["evidence/original_run_new_targets.py.txt"]=F["run_new_targets.py"];
  files["evidence/original_restore_runtime36.py.txt"]=F["restore_runtime36.py"];
  files["adopted_peers/native642_cap9210_review.json"]=I.controlPeerReport;
  files["adopted_peers/native642_cap9210_binding.json"]=I.controlPeerBinding;
  files["adopted_peers/provider337_cap12436_review.json"]=F["author_evidence/provider337/Cap12436_review.json"];
  files["adopted_peers/provider337_cap12436_binding.json"]=F["author_evidence/provider337/Cap12436_binding.json"];
  files["selected339_pairs.json"]=J(selected);files["core673.json"]=I.coreText;
  files["original642_acceptance_projection.json"]=J(acceptance);
  files["retained_artifact_metadata.json"]=J(artifacts);
  files["root_authority/publication_commit.json"]=I.baseText;
  files["root_authority/original642_root_intake.json"]=I.intakeText;
  files["root_authority/original642_batch_projection.json"]=I.batchText;
  files["root_authority/original642_copy337_receipt.json"]=I.providerText;
  files["root_authority/original642_runtime_projection.json"]=I.runtimeText;
  files["root_authority/original642_terminal_run.json"]=I.runText;
  files["root_authority/original642_terminal_jobs.json"]=I.jobsText;
  files["root_authority/original642_artifacts.json"]=I.artifactsText;
  files["root_authority/original642_input_reconstruction.json"]=I.reconstructionText;
  files["root_authority/original642_input_authentication.json"]=J(I.reconstruction);
  files["root_authority/original642_custody.json"]=J({schema:"p196-original642-provider-custody/v1",original_console_acquisitions:1,original_console_status:"PERMANENTLY_CLOSED",root_payload_acquisitions:0,provider_author_original_endpoint_calls:0,provider_author_payload_calls:0,archive_prefix_observed:false,archive_crcs_observed:false,archive_modes_observed:false,prior_original641_observations:"Historical only. Original642 selected suffixes are new outputs in executed642 work roots. No previous ZIP prefix, CRC or raw archive mode is a current pin.",authority_commit:I.base.sha});
  files["root_authority/accepted339_closure.json"]=J({schema:"p196-native643-exact-accepted339-closure/v1",authority_count:673,authority_commit:I.base.sha,target_modules:I.closure.targets.map(x=>x.module),pairs:I.closure.pairs,pair_count:339,prior337_module_order_literal:true,accepted672_and673_included:true,accepted_replay:false});
  files["root_authority/scope_computation.json"]=J({schema:"p196-original642-selected339-scope/v1",authority_count:673,prior_pairs:337,new_pairs:2,selected_pairs:339,source_object_members:678,proof_bytes:265746537,runtime_bytes:560416578,selected_total_bytes:826163115,opened_bodies:679,enclosing_artifact_bytes:1117023216,expanded_bound:1117023216,minimum_transport_disk_free:2010295195,accepted161_in_scope:false,accepted614_in_scope:selected.some(x=>x.ordinal===614)});

  files["adopted_peers/complete_predecessor_adoption.json"]=J({schema:"p196-copy339-predecessor-adoption/v1",status:"FULL_PRIOR_REPORTS_READ_ADOPTED_WITHOUT_REEXECUTION",control:{report:H.id(I.controlPeerReport),binding:H.id(I.controlPeerBinding),independent_checks:9210,complete_function_findings:29,complete_execution_findings:30},provider:{report:H.id(files["adopted_peers/provider337_cap12436_review.json"]),binding:H.id(files["adopted_peers/provider337_cap12436_binding.json"]),independent_checks:12436,complete_functions:12,findings:24},new_scope:"Exact original642 two-success intake and current673 tuple rebinding; current provider not executed. Previous check counts are reused authority, not recounted."});
  files["transport_bound_authorization.json"]=J({schema:"p196-original642-specific-transport-bound/v1",status:"INACTIVE_EXACT_METADATA_ONLY",authority:"Root delegated original642 selected339 continuation on published673. Exact enclosing artifact and equal expanded-member bound; unchanged native resources.",artifact_id:17963728668,artifact_bytes:1117023216,artifact_sha256:"de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1",max_archive_expanded_bytes:1117023216,max_archive_members:10000,max_proof_member_bytes:67108864,runtime_exact_exception_bytes:560416578,proof_bytes:265746537,selected_total_bytes:826163115,selected_member_bodies:679,minimum_disk_free_bytes:2010295195,compression_level:0,proof_resource_changes:false,rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,wall_seconds:1200,max_heartbeats:4000000,download_authorized_now:false,activation_authority:"Root",upload_only_exclusion:"p196_native643_original642_copy339/P196_Original642_52079273754.zip",delete_or_open_nested_archives:false});
  return {files,selected,prior,acceptance};
}
