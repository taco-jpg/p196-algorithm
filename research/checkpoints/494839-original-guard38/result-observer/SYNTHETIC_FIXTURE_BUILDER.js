function makeObserver38AddedFixture(H,scope,mode){
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const members={},put=(path,text)=>{members[path]=text;return H.textPin(text);},putJSON=(path,value)=>put(path,JSON.stringify(value,null,2)+"\n"),syntheticPin=x=>H.textPin(x+"\n");
 const limits={timeout_s:1200,address_space_bytes:6442450944,jobs:1};
 const runtime={archive:syntheticPin("fixture runtime archive"),executable:syntheticPin("fixture runtime executable"),hydration_pin:syntheticPin("fixture hydration"),version:"synthetic-only"};
 const prior=Array.from({length:59},(_,j)=>({index:j,module:"Synthetic.Prior"+j,fixture:true}));
 const snapshotNames=["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","saved_affine_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","guard34_consumption_snapshot","guard36_consumption_snapshot"];
 const P={runtime,limits,official_sdk_modules:["Init"],guard35_pre_entry_snapshot:{fixture:"historical35"},adopted_guard37:null};
 for(const name of snapshotNames)P[name]={fixture:name};
 const providers=[],targets=[],admitted=[],results=[],typeResults=[],inventoryMembers=[];
 const root="adopted_guard37_evidence",sourcePaths=[],driverPaths=[],evidence=[];
 function member(path,pin){inventoryMembers.push({path,pin});return{path,pin};}
 for(let j=0;j<18;j++){
  const module="Synthetic.New"+j,names=Array.from({length:scope.audits[j]},(_,i)=>module+".theorem"+i);
  const out=names.map(n=>"'"+n+"' does not depend on any axioms\n").join(""),err="";
  const sourcePath=root+"/source_"+j+"/SOURCE.lean.txt",driverPath=root+"/source_"+j+"/AUDIT.lean.txt";
  const source=put(sourcePath,"-- SYNTHETIC FIXTURE ONLY\nimport Init\n-- "+module+"\n"),driver=put(driverPath,"-- SYNTHETIC FIXTURE ONLY\nimport "+module+"\n");
  const retained="saved_guard37/New"+j+".olean",object=put(retained,"SYNTHETIC-OBJECT-"+j+"\n");
  const imports=j?["Synthetic.New"+(j-1)]:["Init"];
  const target={index:j,module,source,imports,public_type_count:scope.types[j],audits:names,public_type_audit:{source:driver}};
  const reports=names.map(declaration=>({declaration,axioms:[]}));
  const stdout=H.textPin(out),stderr=H.textPin(err);
  const src={schema:"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1",status:"PASS",exit_code:0,source,candidate_object:object,adoptable_object:true,original_invocations:1,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0,historical_object_reused:false,limits,stdout,stderr,printed_axioms:reports};
  const typ={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",status:mode==="type-rejected"&&j===17?"REJECTED":"PASS",exit_code:0,source:driver,public_type_count:scope.types[j],structure_field_count:0,accepted_provider_source_invocations:0,original_subject_proof_recompilations:0,limits,command:["synthetic-only"],stdout,stderr,printed_axioms:reports};
  const qualified={index:j,module,source,status:"PASS",usable_fresh_object:true,original:src,imported_type_audit:typ};
  const ev={
   consumed:{target,status:"CONSUMED_BEFORE_PROCESS_ENTRY",reentry_allowed:false,unknown_outcome_requires_preservation:true},
   started:{module,source,new_guard_source_compiler_invocations:1,dependency_cache_compiler_invocations:0,pid:100+j},
   source_receipt:src,qualified_receipt:qualified,source_stdout:out,source_stderr:err,
   type_receipt:typ,type_entry:{schema:"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",source:driver,command:typ.command,limits,automatic_retry_allowed:false},
   type_stdout:out,type_stderr:err
  };
  const ep={},paths={};for(const[k,v]of Object.entries(ev)){const path=root+"/source_"+j+"/"+k+".original";ep[k]=typeof v==="string"?put(path,v):putJSON(path,v);paths[k]={path,pin:ep[k]};}
  const om=member("source_"+j+"/New"+j+".olean",object),originalMembers=[om,member("source_"+j+"/SOURCE.lean.txt",source),member("source_"+j+"_public_types/AUDIT.lean.txt",driver)];
  for(const[k,pin]of Object.entries(ep))originalMembers.push(member("fixture_source_"+j+"/"+k,pin));
  originalMembers.push(member("source_"+j+"_public_types/AUDIT.olean",syntheticPin("fixture audit object "+j)));
  const ad={index:j,module,source,object,driver,status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",public_types:scope.types[j],ordered_source_audits:names,ordered_type_audits:names,evidence:ep,object_member:om};
  const p={index:59+j,original_index:mode==="wrong-original-index"&&j===4?5:j,module,source,object,driver,imports,kind:"ORIGINAL_GUARD37_SOURCE_AND_TYPES_PASS",qualification:{path:["source_and_type_admissions",j],whole_row_digest:H.textPin(canon(ad)+"\n"),status:ad.status,new_public_type_credit:0},public_type_count:scope.types[j],ordered_audits:names,evidence:ep,original_object_member:om,original_members:originalMembers,retained_path:retained,archive_acquisitions:0};
  targets.push(target);providers.push(p);admitted.push(ad);results.push(qualified);typeResults.push(typ);sourcePaths.push(sourcePath);driverPaths.push(driverPath);evidence.push(paths);
 }
 const origin={run_id:53109759010,job_id:164460838351,activation_commit:"cb37a5aeea25109135c4d9b6c822d32f6242cfde",attempt:1,root_authenticated_original_custody:true,complete_output_inventory:true};
 const originalManifest=syntheticPin("fixture manifest"),obs=syntheticPin("fixture observed result"),peer=syntheticPin("fixture peer"),archive=syntheticPin("fixture original archive");
 const snapshots=Object.fromEntries(snapshotNames.map(k=>[k,P[k]]));
 const fresh=providers.map(p=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD37_SOURCE_BUILD"}}));
 const b={schema:"P196_ORIGINAL_GUARD37_COMPLETE_BATCH_V1",run_id:origin.run_id,head:origin.activation_commit,attempt:1,manifest:originalManifest,restored_original_cache:prior,results,imported_type_audit_results:typeResults,uninvoked:[],source_compiler_invocations:18,new_guard_source_compiler_invocations:18,imported_type_audit_compiler_invocations:18,restored_provider_compiler_invocations:0,dependency_cache_compiler_invocations:0,...snapshots};
 const k={schema:"P196_ORIGINAL_GUARD37_FRESH_CACHE_V1",restored_rows:prior,rows:[],verified_new_guard_objects:fresh,...snapshots};
 for(const name of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]){b[name]=0;k[name]=0;}
 const rt={archive:runtime.archive,executable:runtime.executable,hydration_receipt:runtime.hydration_pin,version_from_original:runtime.version,version_probe_invocations:0};
 const auth={batch:putJSON(root+"/BATCH.json",b),cache:putJSON(root+"/CACHE.json",k),runtime:putJSON(root+"/RUNTIME.json",rt)};
 for(const[path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])member(path,auth[name]);
 while(inventoryMembers.length<699)member("fixture_padding/"+inventoryMembers.length,syntheticPin("unused fixture member "+inventoryMembers.length));
 const inventory={schema:"P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1",status:"COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED",file_count:699,total_uncompressed_bytes:55270189,unique_blob_count:572,files:inventoryMembers,omissions:[],original_decoded_log_acquired:false,archive};
 auth.inventory=putJSON(root+"/INVENTORY.json",inventory);
 const custody={schema:"P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1",status:"AUTHENTICATED_COMPLETE_ORIGINAL_BYTES",origin,inventory:auth.inventory,archive,original_log_acquired:false,artifact_download_requests:mode==="false-zero-recovery"?0:1,original_endpoint_reacquisitions:0,original_run_reexecutions:0,source_provider_type_reexecutions:0};
 auth.custody=putJSON(root+"/CUSTODY.json",custody);
 const adoption={schema:"P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1",status:"VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS",origin,custody:auth.custody,inventory:auth.inventory,observer_result:obs,observer_peer:peer,comparisons:4294,findings:[],original_provider_count:59,provider_count_after_admission:77,source_and_type_admissions:admitted,rejected_sources:[],consumed:targets.map(t=>({index:t.index,source:t.source})),uninvoked:[],provider_recompilations:0,original_native_archive_acquisitions:0,evidence_recovery_archive_acquisitions:1,new_original_object_bytes:9004424};
 auth.adoption=putJSON(root+"/ADOPTION.json",adoption);auth.observation=obs;auth.observer_peer=peer;
 for(const p of providers)p.qualification.document=auth.adoption;
 const descriptor={adoption_bound:true,providers,authorities:auth,historical35_pre_entry_snapshot:P.guard35_pre_entry_snapshot,original_targets:targets,original_partition:{consumed:adoption.consumed,uninvoked_sources:[]},original_manifest:originalManifest,expected_original_adoption:adoption,expected_root_custody:custody,physical_evidence:{archive},original_inventory_counts:{files:699,raw_bytes:55270189}};
 const descriptorPin=putJSON(root+"/DESCRIPTOR.json",descriptor);
 const records=providers.map(p=>({index:p.index,module:p.module,fixture:"expected copied record"}));
 const retained=providers.map(p=>({path:p.retained_path,pin:p.object}));
 const result={schema:"P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1",fixture:"SYNTHETIC_ONLY",copies:records,retained_and_fully_emitted:retained};
 const resultPath="RESTORED_ADOPTED_GUARD37.json",resultPin=putJSON(resultPath,result);
 const paths=providers.map(p=>"restored_"+p.index+"/RESTORE_RECEIPT.json");for(let j=0;j<18;j++)putJSON(paths[j],records[j]);
 P.guard37_consumption_snapshot=auth;
 P.adopted_guard37={descriptor:descriptorPin,descriptor_path:root+"/DESCRIPTOR.json",providers,expected_records:records,expected_result:result,result_path:resultPath,
  authorities:Object.fromEntries(["adoption","custody","inventory","batch","cache","runtime"].map(k=>[k,{path:root+"/"+k.toUpperCase()+".json",pin:auth[k]}])),
  observation:obs,observer_peer:peer,original_partition:descriptor.original_partition,original_targets:targets,original_manifest:originalManifest,
  inherited_snapshot_fields:snapshotNames,restore_receipt_paths:paths,source_paths:sourcePaths,driver_paths:driverPaths,evidence};
 const cat=Object.fromEntries(Object.entries(members).map(([p,s])=>[p,H.textPin(s)]));
 if(mode==="missing-last-object")delete members[providers[17].retained_path],delete cat[providers[17].retained_path];
 return{fixture_only:true,mode,P,members,cat,restored:prior,ready:prior.map(p=>p.module),
  priorWitnesses:mode==="illegal-added-omission"?[[providers[17].retained_path,providers[17].object]]:[],
  cloudInventory:{adopted_guard37_saved_objects:{objects:retained.map(r=>({...r,retained:true,fully_emitted:true})),copy_result:resultPin,complete:true}}};
}