async function publishFailureRepair(U,H,p,repairPrefix,root,repairScope){
 if(load(p+"_failure_repair_publication")?.status==="PUBLISHED")throw Error("Failure already published");
 const J=x=>JSON.stringify(x,null,2)+"\n",f=load(p+"_failure_preservation"),r=load(p+"_receipt"),e=load(p+"_public_export"),a=load(p+"_activation"),prior=load("current_ledger"),priorLoc=load("current_ledger_location"),add=eval("("+load("DECIMAL_ADD_CODE")+")"),audit=load(p.replace("owner","audit")),repairRoot=load(repairPrefix+"_root"),mod=f.module;
 if(f?.status!=="PASS_ROOT_ORIGINAL_FAILURE_PRESERVED_ZERO_ADMISSION")throw Error("Failure binding absent");
 const ft=J(f),failurePin={path:root+"/ROOT_FAILURE_PRESERVATION.json",...H.fingerprint(ft)},known=add(prior.known_lower_bound_seconds,f.whole_charge);
 const ledger={...prior,historical_evidence:[priorLoc],known_lower_bound_seconds:known,all_column50_known_lower_bound_seconds:known,unique_native_reconciliations:[{run_id:f.run,job_id:f.job,head:f.head,charge_seconds:f.whole_charge,previous_known_lower_bound_seconds:prior.known_lower_bound_seconds,new_known_lower_bound_seconds:known,counted_once:true,compile_seconds_included_not_added_separately:f.compile_charge_included,status:"FAILED_ORIGINAL_COMPILE_ZERO_ADMISSION",preservation:failurePin}],qualification:"The exact complete failed original whole-run charge is added once. No failed object or theorem is admitted. All historical unknowns and pending full receipts remain preserved."},lt=J(ledger),lp={path:root+"/CURRENT_ROOT_LEDGER.json",...H.fingerprint(lt)};
 const cp=load("current_checkpoint"),label=p.replace("owner","source");cp.current_ledger=lp;cp.known_native_lower_bound_seconds=known;cp.pending_native[label]={status:"FAILED_ORIGINAL_SOURCE_REPAIR01_GENUINE_REVIEW_AND_NATIVE_PENDING",failure:failurePin,run:f.run,original:f.source,repair:H.fingerprint(load(repairPrefix)),repair_root:repairRoot};
 if(label==="source293"&&cp.new_obligations?.actual196_outer_ten_temporal_descent){cp.new_obligations.actual196_outer_ten_temporal_descent.status="ORIGINAL_NATIVE_FAILED_LEAN_API_REPAIR_PENDING";cp.new_obligations.actual196_outer_ten_temporal_descent.repair=H.fingerprint(load(repairPrefix));}
 const status={status:"SOURCE_REPAIR_GENUINE_REVIEW_AND_NATIVE_PENDING",source:H.fingerprint(load(repairPrefix)),full_audit:H.fingerprint(audit),original_failure:failurePin,repair_scope:repairScope,conjecture:"OPEN"};
 const rows=[
 {path:root+"/ROOT_FAILURE_PRESERVATION.json",content:ft},{path:root+"/CURRENT_ROOT_LEDGER.json",content:lt},
 {path:root+"/public/LEAN_VERIFICATION.redacted.json",content:e.files.find(x=>x.role==="complete_public_receipt").content},
 {path:root+"/public/COMPLETE_ORIGINAL_COMPILE.log",content:load(p+"_compile_log")},
 {path:root+"/PUBLIC_EXPORT_MANIFEST.json",content:J(e.manifest)},
 {path:root+"/PUBLIC_TRANSPORT_CHECKS.json",content:J({status:e.status,checks:e.checks})},
 {path:root+"/ORIGINAL_ARTIFACT_CUSTODY.json",content:J({run:f.run,job:f.job,head:f.head,artifact:load(p+"_artifacts").artifacts,raw_job:load(p+"_raw_custody"),qualification:"Complete public receipt and original compiler log preserved; failed object never admitted."})},
 {path:repairRoot+"/source/"+mod+".lean.txt",content:load(repairPrefix)},
 {path:repairRoot+"/source/"+mod+"LiteralAudit.lean.txt",sha:H.fingerprint(audit).git_blob_sha1},
 {path:repairRoot+"/EXACT_REPAIR_DELTA.json",content:load(repairPrefix+"_delta_text")},
 {path:repairRoot+"/NATIVE_STATUS.json",content:J(status)},
 {path:a.current_source_authority.source_root+"/NATIVE_STATUS.json",content:J({status:"FAILED_ORIGINAL_NATIVE_SOURCE",failure:failurePin,source_claim_permanently_consumed:true,repair_root:repairRoot,repair:status.source,conjecture:"OPEN"})},
 {path:"research/checkpoints/owner-native-verification/review/publish_failure_repair.js",content:load("PUBLISH_FAILURE_REPAIR_CODE")+"\n"},
 {path:"research/checkpoints/zero-nine-low100-six-exit-exclusion-owner-verification/CURRENT_ROOT_CONTINUATION.json",content:J(cp)}];
 store(p+"_failure_pending_ledger",ledger);store(p+"_failure_pending_ledger_pin",lp);
 const pub=await eval("("+load("PUBLISH_ENTRIES_CODE")+")")(U,rows.map(x=>({mode:"100644",type:"blob",...x})),"Preserve exact failed temporal induction attempt and publish core Lean API repair",p+"_failure_repair_publication");
 if(pub.status==="PUBLISHED"){const loc={commit:pub.commit,...lp};store("current_ledger",ledger);store("current_ledger_location",loc);store("root516_current_prior_accounting",ledger);store("root_latest_ledger_locator",loc);store("current_checkpoint",cp);store(repairPrefix+"_publication",pub);store(p+"_failure_root",root);}
 return{publication:pub,ledger:lp,known_lower:known,source:status.source,repair_root:repairRoot};
}
