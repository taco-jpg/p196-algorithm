async function publishAdmission3(U,H,p,root,scope){
 const old=load(p+"_admission_publication");if(old?.status==="PUBLISHED")throw Error("Already published admission");
 const prepare=eval("("+load("OWNER_ADMISSION_PREPARE_CODE")+")"),J=x=>JSON.stringify(x,null,2)+"\n";
 prepare(p,root,scope,H);
 const rows=load(p+"_admission_rows"),admission=load(p+"_admission"),ap={path:root+"/ROOT_COMPONENT_ADMISSION.json",...H.fingerprint(load(p+"_admission_text"))},prior=load("current_ledger"),priorLoc=load("current_ledger_location"),r=load(p+"_receipt"),x=load(p+"_native_expected"),add=eval("("+load("DECIMAL_ADD_CODE")+")");
 if(prior.unique_native_reconciliations.some(z=>z.run_id===x.run))throw Error("Repeated run charge");
 const next=add(prior.all_column50_known_lower_bound_seconds,r.current_runner_charge_seconds),ledger={...prior,all_column50_known_lower_bound_seconds:next,known_lower_bound_seconds:next,historical_evidence:[priorLoc],unique_native_reconciliations:[{run_id:x.run,job_id:x.job,head:x.head,charge_seconds:r.current_runner_charge_seconds,previous_known_lower_bound_seconds:prior.all_column50_known_lower_bound_seconds,new_known_lower_bound_seconds:next,counted_once:true,all_leaf_seconds_included_not_added_separately:true,status:"ADMITTED",admission:ap}],qualification:"One new actual original native whole-run charge added once. All prior unknowns, pending whole receipts and exact prior ledger are preserved."};
 const ledgerText=J(ledger),lp={path:root+"/CURRENT_ROOT_LEDGER.json",...H.fingerprint(ledgerText)};
 rows.push({path:lp.path,mode:"100644",type:"blob",content:ledgerText});
 const status={schema:"P196_CURRENT_SOURCE_STATUS_V1",status:admission.status,source:load(p+"_activation").current_source_authority.source,source_review:admission.genuine_source_peer,admission:ap,native:admission.native,mathematical_admission:true,conjecture:"OPEN",scope};
 rows.push({path:load(p+"_targets")[0].source_origin_root+"/NATIVE_STATUS.json",mode:"100644",type:"blob",content:J(status)});
 const pub=await eval("("+load("PUBLISH_ENTRIES_CODE")+")")(U,rows,"Admit exact native result "+admission.module,p+"_admission_publication");
 if(pub.status==="PUBLISHED"){store("current_ledger",ledger);store("current_ledger_location",{commit:pub.commit,...lp});store("root516_current_prior_accounting",ledger);store("root_latest_ledger_locator",{commit:pub.commit,...lp});store(p+"_admission_pin",ap);store(p+"_admission_ledger_pin",lp);store(p+"_admission_rows",null);}
 return{publication:pub,admission:ap,ledger:lp,known_lower:next,object:admission.object};
}
