async function publishOriginalPairFailure(scope){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),sum=eval("("+load("root199_exact_decimal_sum_code")+")"),json=x=>JSON.stringify(x,null,2)+"\n",p="rootPairDATA_current",key=p+"_"+scope,pubKey="root"+scope+"_pair_full_failure_publication";
 if(load(pubKey+"_published"))return load(pubKey+"_published");
 if(load(pubKey+"_candidate"))throw Error("Resume existing exact publication candidate; do not repeat charge");
 if(!load(pubKey+"_prepared")){
  const intake=load(key+"_intake"),r=load(key+"_receipt"),raw=load(key+"_receipt_raw"),dec=load(key+"_decoded"),markers=load(key+"_markers"),extras=load(key+"_extras");
  if(!intake||intake.status!=="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"||intake.checks.some(x=>!x.pass)||!dec.transport_verified||dec.files.length!==1||dec.files[0].body!==raw)throw Error("Complete original intake required");
  const ledger=JSON.parse(JSON.stringify(load("root516_current_prior_accounting"))),cp=JSON.parse(JSON.stringify(load("root516_current_checkpoint"))),costKey="unique_native"+scope+"_failed_reconciliation";
  if(ledger[costKey]||Object.entries(ledger).some(([k,v])=>k.includes("reconciliation")&&v?.run_id===intake.original_run))throw Error("Original run already charged");
  const before=ledger.all_column50_known_lower_bound_seconds,after=sum(before,intake.whole_original_charge_seconds),root="research/checkpoints/original-native"+scope+"-full-failure";
  const cost={schema:"p196-root797-unique-original-failure-cost-v1",scope,run_id:intake.original_run,job_id:intake.original_job,head:intake.original_head,status:scope==="240diag1"?"BOUNDED_DIAGNOSTIC_TIMEOUT_ZERO_ADMISSION":"FAILED_SOURCE_ZERO_ADMISSION",whole_original_charge_seconds:intake.whole_original_charge_seconds,whole_original_charge_ns_decimal:intake.whole_original_charge_ns,leaf_seconds_included_not_added:intake.leaf_seconds_not_added,counted_once:true,known_lower_before:before,known_lower_after:after,data_recovery_transport_seconds_separate:intake.data_recovery.transport_seconds,public_receipt_git:dec.manifest.public_receipt.git_blob_sha1,original_receipt_git:dec.manifest.original_receipt.git_blob_sha1,reported_cumulative_total_not_added:r.all_column50_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"};
  const files={},add=(path,body)=>files[root+"/"+path]=body;
  add("LEAN_VERIFICATION.redacted.json",raw);add("ROOT_FULL_FAILURE_INTAKE.json",json(intake));add("UNIQUE_NATIVE_COST.json",json(cost));add("ACTUAL_DATA_STDOUT.txt",load(key+"_stdout"));add("PUBLIC_EVIDENCE_MANIFEST.json",json(dec.manifest));
  add("DATA_BOUND_DONE.json",json({BOUND:markers.BOUND,EXTRA:markers.EXTRA.map(x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="base64"))),DONE:markers.DONE}));
  for(const extra of Object.values(extras))add(extra.metadata.path,extra.body);
  add("ORIGINAL_NATIVE_ACTIVATION.json",load("root"+scope+"_native_activation_raw"));
  ledger[costKey]=cost;ledger.all_column50_known_lower_bound_seconds=after;ledger.known_lower_bound_seconds=after;ledger.current_other_in_flight_runs=(ledger.current_other_in_flight_runs??[]).filter(x=>x.scope!==scope&&x.run_id!==intake.original_run);ledger.pending_unadded_run_ids=(ledger.pending_unadded_run_ids??[]).filter(x=>x!==intake.original_run);
  cp["original"+scope+"_full_failure_closed"]={status:intake.status,intake_path:root+"/ROOT_FULL_FAILURE_INTAKE.json",intake:H.fingerprint(json(intake)),log:intake.raw_original_log,receipt:dec.manifest.public_receipt,cost,diagnostic:intake.diagnostic,admitted:false,publication:"SELF_AT_PUBLICATION"};
  cp.pending_actual_runs=(cp.pending_actual_runs??[]).filter(x=>x.scope!==scope&&x.run_id!==intake.original_run);cp.known_current_lower_bound_seconds=after;cp.p196_status="UNRESOLVED";cp.coordination_cursor=load("root198_serotine_cursor");
  cp.current_data_recovery.pair237240.results??={};cp.current_data_recovery.pair237240.results[scope]={status:intake.status,actual_recovery:intake.data_recovery,intake:H.fingerprint(json(intake)),publication:"SELF_AT_PUBLICATION"};
  cp.current_data_recovery.pair237240.status=["237t1","240diag1"].every(s=>cp["original"+s+"_full_failure_closed"])?"BOTH_ORIGINAL_FAILURES_CLOSED_NO_NEW_NATIVE":"ONE_ORIGINAL_FAILURE_CLOSED_OTHER_PENDING";
  if(scope==="237t1"){cp.original237t1_failed_observation.full_original_receipt_recovered=true;cp.original237t1_failed_observation.status="ACTUAL_FAILED_SOURCE_FULL_RECEIPT_CLOSED";cp.original237t1_failed_observation.whole_cost=intake.whole_original_charge_seconds;cp.original237t1_failed_observation.whole_cost_status="EXACT_ORIGINAL_WRAPPER_COST_CLOSED_ONCE";}
  else{cp.diagnostic240_actual_observation.full_receipt_recovered=true;cp.diagnostic240_actual_observation.whole_cost=intake.whole_original_charge_seconds;cp.diagnostic240_actual_observation.status="ACTUAL_BOUNDED_DIAGNOSTIC_FULL_RECEIPT_CLOSED";}
  if(cp.original237t1_full_failure_closed){cp.original237t1_failed_observation.status="ACTUAL_FAILED_SOURCE_FULL_RECEIPT_CLOSED";cp.original237t1_failed_observation.whole_cost=cp.original237t1_full_failure_closed.cost.whole_original_charge_seconds;cp.original237t1_failed_observation.whole_cost_status="EXACT_ORIGINAL_WRAPPER_COST_CLOSED_ONCE";}
  files["research/checkpoints/root516-current/CHECKPOINT.json"]=json(cp);files["research/checkpoints/root516-current/ACCOUNTING.json"]=json(ledger);
  files["research/checkpoints/root797-runtime-recovery3/PUBLISH_ORIGINAL_PAIR_FAILURE.js"]=load("root797_publish_original_pair_failure_code")+"\n";
  store(pubKey+"_prepared",{files,root,cost,cp,ledger});
 }
 const prepared=load(pubKey+"_prepared"),out=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(pubKey,prepared.files,"Preserve original "+scope+" full failure evidence and reconcile whole cost once");
 const cp=prepared.cp;cp["original"+scope+"_full_failure_closed"].publication=out.commit;cp.current_data_recovery.pair237240.results[scope].publication=out.commit;
 store("root516_current_checkpoint",cp);store("root516_current_prior_accounting",prepared.ledger);store("root198_current_known_lower_bound",prepared.cost.known_lower_after);store("root"+scope+"_full_failure_unique_cost",prepared.cost);store("root"+scope+"_full_failure_publication",out);
 return {...out,scope,whole_charge:prepared.cost.whole_original_charge_seconds,known_lower_bound:prepared.cost.known_lower_after};
}
