async function publishAdmittedNative(scope,prefix,message){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()"),clone=x=>JSON.parse(JSON.stringify(x));
 const d=load("root"+scope+"_decoded_native"),r=load("root"+scope+"_actual_receipt"),admission=load("root"+scope+"_root_component_admission"),target=load("root"+scope+"_exact_target_specs")[0],cf=load("root"+scope+"_controller_files"),module=target.module,object=d.files.find(x=>x.role==="admitted_leaf_object"),run=load("root"+scope+"_native_run_binding");
 if(!admission||!admission.root_independent_checks.every(x=>x.pass))throw Error("Actual native intake not complete");
 if(load("root"+scope+"_charge_counted_once"))throw Error("Charge already counted; recover existing prepared files/publication rather than recreate admission");
 const priorKnown=load("root198_current_known_lower_bound"),next=eval("("+load("root516_sum_exact_decimals_code")+")")(priorKnown,r.current_runner_charge_seconds);
 const receipt=d.files.find(x=>x.role==="complete_public_receipt");
 const cost={schema:"p196-root-unique-native"+scope+"-charge-v1",run_id:run.run_id,prior_known_lower_bound_seconds:priorKnown,actual_whole_wrapper_seconds:r.current_runner_charge_seconds,new_known_lower_bound_seconds:next,complete_public_receipt:receipt.identity,original_receipt:d.manifest.original_receipt,all_leaf_seconds_included_not_added_separately:true,reported_cumulative_total_not_added:r.all_column50_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"};
 const files={[prefix+"/LEAN_VERIFICATION.redacted.json"]:receipt.body};
 for(const item of d.files.filter(x=>/_log$/.test(x.role)))files[prefix+"/"+item.path]=item.body;
 files[prefix+"/source/"+module+".lean"]=cf["source/"+module+".lean.txt"];
 files[prefix+"/source/"+module+"Audit.lean"]=cf["source/"+module+"Audit.lean.txt"];
 if(typeof files[prefix+"/source/"+module+".lean"]!=="string"||typeof files[prefix+"/source/"+module+"Audit.lean"]!=="string")throw Error("Exact original source bodies missing");
 const parts=object.parts.map(p=>{const {body,...pin}=p;const path=prefix+"/objects_encoded/"+module+".part"+String(p.order).padStart(3,"0")+".b64.txt";files[path]=body;return {...pin,path};});
 const transport={schema:"p196-original-object-base64-custody-v1",module,encoding:"base64",original_object:object.identity,parts,decoding:"Concatenate base64 text parts in order then decode; nonfinal parts have no padding.",verified_roundtrip:true,original_native_run_id:run.run_id,no_native_rerun:true};
 files[prefix+"/OBJECT_TRANSPORT.json"]=JSON.stringify(transport,null,2)+"\n";files[prefix+"/ROOT_COMPONENT_ADMISSION.json"]=JSON.stringify(admission,null,2)+"\n";files[prefix+"/UNIQUE_RUN_COST.json"]=JSON.stringify(cost,null,2)+"\n";
 const ledger=clone(load("root516_current_prior_accounting"));ledger.all_column50_known_lower_bound_seconds=next;ledger["unique_native"+scope+"_reconciliation"]=cost;ledger.current_other_in_flight_runs=(ledger.current_other_in_flight_runs||[]).filter(x=>x.scope!==scope&&x.run_id!==run.run_id);
 ledger.historical_evidence.push({kind:"actual_native"+scope+"_accepted_component",run_id:run.run_id,head:run.head,status:admission.component_status,charge_seconds:r.current_runner_charge_seconds,charge_status:"EXACT_ORIGINAL_TERMINAL_RECEIPT_BOUND",already_included_in_known_lower_bound:true,complete_public_receipt_git:receipt.identity.git_blob_sha1,admission_git_blob_sha1:h.fingerprint(files[prefix+"/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1});
 store("root"+scope+"_admission_prefix",prefix);store("root"+scope+"_component_admission_files",files);store("root"+scope+"_charge_counted_once",cost);store("root"+scope+"_unique_run_cost",cost);store("root198_current_known_lower_bound",next);store("root516_current_prior_accounting",ledger);
 const pub=await eval("("+load("root516_publish_text_files_code")+")")("root"+scope+"_component_admission",files,message);
 const ap=h.fingerprint(files[prefix+"/ROOT_COMPONENT_ADMISSION.json"]),carrier={module,encoding:"base64",parts:parts.map(p=>({...p,commit:pub.commit})),expected_object:object.identity,admission:{scope:"REUSE_NEW_NATIVE"+scope+"_ACCEPTED_COMPONENT_WITHOUT_RECOMPILE_OR_REPLAY",path:prefix+"/ROOT_COMPONENT_ADMISSION.json",...ap,source_git_blob_sha1:target.source_git_sha1,native_run_id:run.run_id,commit:pub.commit}};
 store("root"+scope+"_accepted_carrier",carrier);
 const updated=load("root516_current_prior_accounting");updated.historical_evidence.at(-1).admission_commit=pub.commit;store("root516_current_prior_accounting",updated);
 return {scope,module,publication:pub,admission:ap,object:object.identity,part_count:parts.length,unique_wrapper_charge:r.current_runner_charge_seconds,new_known_lower_bound:next};
}
