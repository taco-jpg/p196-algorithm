function buildGuard20SyntheticFixture(materials,modes){
 const api=Function(materials.observerRaw+";return{utf8,textPin,bytesPin,equal};")(),P=JSON.parse(materials.planRaw),M=JSON.parse(materials.manifestRaw),bundle=JSON.parse(materials.sourceBundleRaw),files=new Map();
 const prior=P.providers.map(p=>({path:p.transport.retained_path,pin:p.transport.payload})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const origin={run_id:100020,job_id:200020,activation_commit:"cccccccccccccccccccccccccccccccccccccccc",stage_commit:"dddddddddddddddddddddddddddddddddddddddd",attempt:1,original_job_completed:true,root_custody_record:api.textPin("SYNTHETIC ROOT CUSTODY ONLY"),original_inventory:api.textPin("SYNTHETIC ORIGINAL INVENTORY ONLY"),root_authenticated_original_custody:true,complete_output_inventory:true,original_run_reexecutions:0,original_endpoint_reacquisitions:0,original_decoded_log_acquired:true};
 const putText=(path,raw)=>{files.set(path,api.utf8(raw));return api.textPin(raw);};
 const put=(path,value)=>putText(path,JSON.stringify(value,null,2)+"\n");
 putText("prior_object_carriers/CARRIER_CATALOG.json",materials.catalogueRaw);
 put(P.omission_inventory_path,{schema:P.omission_inventory_schema,task:P.task,run_id:origin.run_id,head:origin.activation_commit,scope:"PRIOR_PROVIDER_PAYLOADS_ONLY",catalogue:{path:"prior_object_carriers/CARRIER_CATALOG.json",pin:P.prior_carrier_catalog},configured:true,complete:true,expected:prior,retained_and_omitted:prior,missing:[],expected_count:41,omitted_count:41,omitted_payload_bytes:27821393,artifact_retention:true,new_source_type_object_payloads_omitted:0,source_or_provider_or_type_execution:0});
 const act={schema:"P196_ORIGINAL_GUARD_ACTIVATION_V1",status:"ROOT_ACTIVATED",task:P.task,controller:P.frozen.controller,authority:P.frozen.authority,manifest:P.manifest,selection:P.selection,workflow:P.frozen.workflow,stage_commit:origin.stage_commit,automatic_retry_allowed:false};
 const actPin=put("ACTIVATE.json",act);
 put("ACTIVATION_CUSTODY.json",{whole_activation:act,stage_files:[{path:P.checkpoint_root+"/CONTROLLER.py",pin:P.frozen.controller},{path:P.checkpoint_root+"/AUTHORITY.json",pin:P.frozen.authority},{path:P.checkpoint_root+"/MANIFEST.json",pin:P.manifest},{path:P.checkpoint_root+"/SELECTION.json",pin:P.selection},{path:P.workflow_path,pin:P.frozen.workflow}],activation_commit:origin.activation_commit,stage_commit:origin.stage_commit,run_id:origin.run_id,run_attempt:1,compiler_invocations:0,...P.frozen,whole_run_metadata:{id:origin.run_id,head_sha:origin.activation_commit,event:"push",head_branch:"main",run_attempt:1,run_number:1,repository:{full_name:P.repository},path:P.workflow_path},whole_activation_commit:{sha:origin.activation_commit,parents:[{sha:origin.stage_commit}],files:[{filename:P.activation_path,status:"added",sha:actPin.git_blob}]}});
 putText("MANIFEST.json",materials.manifestRaw);putText("SELECTION.json",materials.selectionRaw);putText("AUTHORITY.json",materials.authorityRaw);
 put("RUNTIME.json",{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const restored=materials.restoreRecords;
 for(let i=0;i<P.providers.length;i++)put(P.providers[i].restore_receipt_path,restored[i]);
 put("RESTORED_GUARD19_SUBSET.json",{schema:"P196_ORIGINAL_GUARD20_EXACT_SUBSET_COPY_RESULT_V1",descriptor:P.guard19_snapshot,rows:restored,scope_retention:"Immutable whole-row locators and canonical digests; no original scope changed",source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0});
 const ready=new Set(P.providers.map(p=>p.module)),results=[],uninvoked=[],typeResults=[],fresh=[];
 const prefix="/SYNTHETIC_ONLY",lean=prefix+"/native311-runtime-"+origin.run_id+"/lean-4.19.0-linux/bin/lean",out=prefix+"/p196-original-guard20-"+origin.run_id;
 for(const t of P.targets){
   const folder="source_"+t.index,blocked=t.imports.filter(x=>!P.official_sdk_modules.includes(x)&&!ready.has(x));
   if(blocked.length){const u={index:t.index,module:t.module,source:t.source,role:t.role,status:"EXPLICIT_UNINVOKED",blocked_imports:blocked,compiler_invocations:0};put(folder+"/UNINVOKED.json",u);uninvoked.push(u);continue;}
   const mode=modes[t.index]||"REJECTED",pass=mode==="PASS"||mode==="TYPE_REJECTED",command=[lean,"-j","1","-o",out+"/"+t.source_object_path,t.relative_source];
   put(folder+"/SOURCE_CONSUMED.json",{status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:M.build_order[t.index],limits:P.limits,role:t.role,historical_object_reused:false,reentry_allowed:false,unknown_outcome_requires_preservation:true,command});
   put(folder+"/PROCESS_STARTED.json",{role:t.role,module:t.module,source:t.source,pid:900+t.index,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1});
   putText(t.source_path,bundle.rows[t.index].full_source);
   const printed=pass?t.ordered_audits.map(declaration=>({declaration,axioms:[]})):[];
   const stdout=putText(folder+"/STDOUT.txt",pass?printed.map(r=>"'"+r.declaration+"' does not depend on any axioms").join("\n")+"\n":"SYNTHETIC source rejection; no compiler was run\n");
   const stderr=putText(folder+"/STDERR.txt","");
   const object=pass?putText(t.source_object_path,"SYNTHETIC NON-LEAN OBJECT "+t.index+"\n"):null;
   const sr={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",module:t.module,source:t.source,role:t.role,limits:P.limits,exit_code:pass?0:1,elapsed_seconds:0.01,original_invocations:1,dependency_cache_compiler_invocations:0,new_guard_source_compiler_invocations:1,historical_object_reused:false,historical_registry_or_ledger_writes:0,status:pass?"PASS":"REJECTED",adoptable_object:pass,candidate_object:object,printed_axioms:printed,stdout,stderr};
   put(folder+"/RECEIPT.json",sr);
   const q={index:t.index,module:t.module,source:t.source,role:t.role,original:sr,historical_object_reused:false,historical_registry_or_ledger_writes:0,evidence_kind:t.evidence_kind,status:pass?"PASS":"REJECTED",usable_fresh_object:pass};
   if(pass){
     const tc=[lean,"-j","1","-o",out+"/"+t.type_folder+"/Audit.olean",t.driver.relative_source];
     const tp=mode==="PASS",ta=t.driver.audits.map(declaration=>({declaration,axioms:[]}));
     put(t.type_folder+"/AUDIT_ENTRY.json",{schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:t.driver.source,limits:P.limits,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,automatic_retry_allowed:false,command:tc});
     putText(t.type_folder+"/AUDIT.lean.txt",bundle.rows[t.index].full_driver);
     const ts=putText(t.type_folder+"/STDOUT.txt",tp?ta.map(r=>"'"+r.declaration+"' does not depend on any axioms").join("\n")+"\n":"SYNTHETIC type rejection; no compiler was run\n"),te=putText(t.type_folder+"/STDERR.txt","");
     const ar={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",source:t.driver.source,command:tc,limits:P.limits,public_type_count:t.driver.public_type_count,structure_field_count:t.driver.structure_field_count||0,exit_code:tp?0:1,elapsed_seconds:0.01,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false,status:tp?"PASS":"REJECTED",stdout:ts,stderr:te,printed_axioms:tp?ta:[]};
     put(t.type_folder+"/RECEIPT.json",ar);q.imported_type_audit=ar;typeResults.push(ar);
     if(tp){putText(t.type_folder+"/Audit.olean","SYNTHETIC NON-LEAN AUDIT OBJECT "+t.index+"\n");ready.add(t.module);fresh.push({module:t.module,fresh:{object,source:t.source,index:t.index,origin:"ORIGINAL_GUARD20_SOURCE_BUILD"}});}
     else{q.status="IMPORT_TYPE_AUDIT_REJECTED";q.usable_fresh_object=false;}
   }
   put(folder+"/QUALIFIED_RECEIPT.json",q);results.push(q);
 }
 const native=restored.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"),external=restored.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS");
 put("BATCH_RECEIPT.json",{schema:"P196_ORIGINAL_GUARD20_COMPLETE_BATCH_V1",task:P.task,selection:P.selection,manifest:P.manifest,guard19_snapshot:P.guard19_snapshot,run_id:origin.run_id,head:origin.activation_commit,attempt:1,results,uninvoked,imported_type_audit_results:typeResults,restored_original_cache:restored,root361_restored_original_cache:external,new_guard_source_compiler_invocations:results.length,source_compiler_invocations:results.length,imported_type_audit_compiler_invocations:typeResults.length,prior_fresh_objects_copied:20,root361_objects_copied:21,restored_provider_compiler_invocations:0,dependency_cache_compiler_invocations:0,root361_new_full_public_type_audits:0,prior_passed_type_audit_reexecutions:0,quarantined_original_objects_copied:0,quarantined_original_proof_recompilations:0,quarantined_imported_type_audit_compiler_invocations:0,old_original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0,global_prior_qualification_scope_unchanged:true,automatic_retry_allowed:false,separate_official_object_checker:false});
 put("FRESH_CACHE_MANIFEST.json",{schema:"P196_ORIGINAL_GUARD20_FRESH_CACHE_V1",guard19_snapshot:P.guard19_snapshot,prior_ready_object_count:41,copied_dependency_count:41,native_objects_copied:20,root361_objects_copied:21,required_prior_object_bytes:37121016,omitted_qualified_objects:48,available_current_provider_count:61,omitted_available_current:20,historical_qualified_omissions_retained:28,global_prior_qualification_scope_unchanged:true,native_restored_rows:native,root361_restored_rows:external,restored_rows:restored,rows:[],verified_new_guard_objects:fresh,root361_new_full_public_type_audits:0,dependency_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_passed_type_audit_reexecutions:0,historical_registry_or_ledger_writes:0,old_original_endpoint_requests:0,old_archive_downloads:0,quarantined_original_objects_copied:0,quarantined_original_proof_recompilations:0});
 const input={schema:"P196_GUARD20_ORIGINAL_RESULT_INPUT_V1",custody_mode:"ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED",origin,members:[],omission_markers:prior.map(r=>({path:r.path,pin:r.pin,artifact_bytes_retained:true,catalogue:P.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}))};
 const refresh=()=>{input.members=[...prior,...Array.from(files,([path,b])=>({path,pin:api.bytesPin(b)}))];};
 const readMember=async(path)=>{if(!files.has(path))throw Error("SYNTHETIC missing original bytes: "+path);return files.get(path);};
 const readJSON=path=>JSON.parse(Function(materials.observerRaw+";return decodeUtf8Strict;")()(files.get(path)));
 refresh();
 return{qualification:"SYNTHETIC ONLY; fabricated receipts and non-Lean object bytes test observer branches, never native evidence",input,files,put,putText,refresh,readMember,readJSON};
}
