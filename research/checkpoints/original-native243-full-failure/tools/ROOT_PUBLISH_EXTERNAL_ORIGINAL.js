async function publishExternalOriginalFailure(scope,separateAcquisitionSeconds){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),sum=eval("("+load("root199_exact_decimal_sum_code")+")"),json=x=>JSON.stringify(x,null,2)+"\n",p="root"+scope,key=p+"_external_full_failure_publication";
 if(load(key+"_published"))return load(key+"_published");
 if(!load(key+"_prepared")){
  const intake=load(p+"_external_original_failure_intake"),r=load(p+"_full_failure_public_receipt"),externalFiles=load(p+"_data_public_files");
  if(!intake||intake.status!=="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"||intake.checks.some(x=>!x.pass))throw Error("No complete original intake");
  const ledger=JSON.parse(JSON.stringify(load("root516_current_prior_accounting"))),cp=JSON.parse(JSON.stringify(load("root516_current_checkpoint"))),costKey="unique_native"+scope+"_failed_reconciliation";
  if(ledger[costKey]||Object.entries(ledger).some(([k,v])=>k.includes("reconciliation")&&v?.run_id===intake.original_run))throw Error("Run already charged");
  const before=ledger.all_column50_known_lower_bound_seconds,after=sum(before,intake.whole_original_charge_seconds),root="research/checkpoints/original-native"+scope.toLowerCase()+"-full-failure";
  const cost={schema:"p196-root797-unique-external-original-failure-cost-v1",scope,run_id:intake.original_run,job_id:intake.original_job,head:intake.original_head,artifact_id:intake.artifact.id,status:"FAILED_SOURCE_ZERO_ADMISSION",whole_original_charge_seconds:intake.whole_original_charge_seconds,whole_original_charge_ns_decimal:intake.whole_original_charge_ns,leaf_seconds_included_not_added:intake.leaf_seconds_not_added,counted_once:true,known_lower_before:before,known_lower_after:after,external_data_acquisition_seconds_separate:separateAcquisitionSeconds,public_receipt_git:intake.complete_public_receipt.git_blob||intake.complete_public_receipt.git_blob_sha1,original_receipt_git:intake.complete_original_receipt.git_blob||intake.complete_original_receipt.git_blob_sha1,reported_cumulative_total_not_added:r.all_column50_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"};
  const files={};for(const [path,body]of Object.entries(externalFiles))files[root+"/"+path]=body;
  files[root+"/ROOT_FULL_FAILURE_INTAKE.json"]=json(intake);files[root+"/UNIQUE_NATIVE_COST.json"]=json(cost);
  files[root+"/EXTERNAL_COMPLETE_PUBLIC_RECORDS.json"]=load(p+"_data_complete_raw");files[root+"/EXTERNAL_PUBLICATION_RECEIPT.json"]=load(p+"_data_receipt_raw");files[root+"/ROOT_OBSERVED_JOB.log"]=load(p+"_actual_job_stdout");
  files[root+"/tools/ROOT_INTAKE_EXTERNAL_ORIGINAL.js"]=load("root797_intake_external_original_failure_code")+"\n";
  files[root+"/tools/ROOT_PUBLISH_EXTERNAL_ORIGINAL.js"]=load("root797_publish_external_original_failure_code")+"\n";
  if(load(p+"_external_failure_schema_view")){files[root+"/tools/ROOT_EXTERNAL_SCHEMA_VIEW.js"]=load("root797_external_failure_view_code")+"\n";files[root+"/ROOT_EXTERNAL_SCHEMA_VIEW_DELTA.json"]=json(load("root797_external390_intake_delta"));}
  ledger[costKey]=cost;ledger.all_column50_known_lower_bound_seconds=after;ledger.known_lower_bound_seconds=after;ledger.current_other_in_flight_runs=(ledger.current_other_in_flight_runs||[]).filter(x=>x.scope!==scope&&x.run_id!==intake.original_run);ledger.pending_unadded_run_ids=(ledger.pending_unadded_run_ids||[]).filter(x=>x!==intake.original_run);
  cp["original"+scope+"_full_failure_closed"]={status:intake.status,intake_path:root+"/ROOT_FULL_FAILURE_INTAKE.json",intake:H.fingerprint(json(intake)),log:intake.raw_original_log,receipt:intake.complete_public_receipt,cost,admitted:false,publication:"SELF_AT_PUBLICATION"};
  cp.pending_actual_runs=(cp.pending_actual_runs||[]).filter(x=>x.scope!==scope&&x.run_id!==intake.original_run);cp.known_current_lower_bound_seconds=after;cp.p196_status="UNRESOLVED";cp.coordination_cursor=load("root198_serotine_cursor");
  cp.current_data_recovery??={};cp.current_data_recovery.external_failed_artifacts??={};cp.current_data_recovery.external_failed_artifacts[scope]={status:intake.status,external_peer:intake.external_data_peer,Root_original_downloads:0,external_acquisition_seconds_separate:separateAcquisitionSeconds,publication:"SELF_AT_PUBLICATION"};
  if(cp["original"+scope+"_failed_observation"])Object.assign(cp["original"+scope+"_failed_observation"],{full_original_receipt_pending:false,raw_compile_log_recovery_pending:false,full_original_receipt_recovered:true,status:"ACTUAL_FAILED_SOURCE_FULL_RECEIPT_CLOSED",whole_charge_seconds:intake.whole_original_charge_seconds,whole_cost_status:"EXACT_ORIGINAL_WRAPPER_COST_CLOSED_ONCE",raw_original_log:intake.raw_original_log});
  files["research/checkpoints/root516-current/CHECKPOINT.json"]=json(cp);files["research/checkpoints/root516-current/ACCOUNTING.json"]=json(ledger);
  store(key+"_prepared",{files,root,cost,cp,ledger});
 }
 const prepared=load(key+"_prepared"),out=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(key,prepared.files,"P196: preserve complete original "+scope+" failure and reconcile unique whole charge");
 const cp=prepared.cp;cp["original"+scope+"_full_failure_closed"].publication=out.commit;cp.current_data_recovery.external_failed_artifacts[scope].publication=out.commit;
 store("root516_current_checkpoint",cp);store("root516_current_prior_accounting",prepared.ledger);store("root198_current_known_lower_bound",prepared.cost.known_lower_after);store(p+"_full_failure_unique_cost",prepared.cost);store(p+"_full_failure_publication",out);
 return{...out,scope,whole_charge:prepared.cost.whole_original_charge_seconds,known_lower_bound:prepared.cost.known_lower_after};
}
