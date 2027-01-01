
 let addedResult37=null;
 {
 const ap=P.adopted_guard37,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original37 added-provider descriptor",descriptor?.providers,ap.providers);
 ok("Original37 descriptor closed-adoption binding",descriptor?.adoption_bound===true);
 eq("Original37 exact all-eight authority snapshot",descriptor?.authorities,P.guard37_consumption_snapshot);
 eq("Original37 historical35 remains separate",descriptor?.historical35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 eq("Exact original37 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult37=await json(ap.result_path,null,false);
 eq("Exact eighteen-object original37 copy result",addedResult37,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 eq("Original37 whole adopted authority",adoption,descriptor?.expected_original_adoption);
 eq("Original37 whole authenticated archive custody",custody,descriptor?.expected_root_custody);
 ok("Original37 exact eighteen-admission authority",adoption?.schema==="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS"&&adoption?.comparisons===4294&&adoption?.findings?.length===0&&adoption?.original_provider_count===59&&adoption?.provider_count_after_admission===77&&adoption?.source_and_type_admissions?.length===18&&adoption?.rejected_sources?.length===0&&adoption?.consumed?.length===18&&adoption?.uninvoked?.length===0&&adoption?.provider_recompilations===0&&adoption?.original_native_archive_acquisitions===0&&adoption?.evidence_recovery_archive_acquisitions===1&&adoption?.new_original_object_bytes===9004424);
 eq("Original37 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original37 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original37 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original37 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original37 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original37 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original37 authenticated complete archive custody",custody?.schema==="P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1"&&custody?.status==="AUTHENTICATED_COMPLETE_ORIGINAL_BYTES"&&adoption?.origin?.root_authenticated_original_custody===true&&adoption?.origin?.complete_output_inventory===true&&custody?.origin?.run_id===53109759010&&custody?.origin?.run_id===adoption?.origin?.run_id&&custody?.origin?.run_id===b?.run_id&&custody?.origin?.job_id===164460838351&&custody?.origin?.job_id===adoption?.origin?.job_id&&custody?.origin?.activation_commit==="cb37a5aeea25109135c4d9b6c822d32f6242cfde"&&custody?.origin?.activation_commit===adoption?.origin?.activation_commit&&custody?.origin?.activation_commit===b?.head&&custody?.origin?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 eq("Original37 custody inventory",custody?.inventory,ap.authorities.inventory.pin);
 eq("Original37 historical recovered archive identity",custody?.archive,descriptor?.physical_evidence?.archive);
 ok("Original37 one historical evidence recovery and no current replay",custody?.original_log_acquired===false&&custody?.artifact_download_requests===1&&custody?.original_endpoint_reacquisitions===0&&custody?.original_run_reexecutions===0&&custody?.source_provider_type_reexecutions===0);
 ok("Original37 complete ZIP-member inventory",inventory?.schema==="P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1"&&inventory?.status==="COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED"&&inventory?.file_count===699&&inventory?.total_uncompressed_bytes===55270189&&inventory?.unique_blob_count===572&&inventory?.files?.length===699&&equal(inventory?.omissions,[])&&inventory?.original_decoded_log_acquired===false);
 eq("Original37 exact retained inventory count contract",descriptor?.original_inventory_counts,{files:699,raw_bytes:55270189});
 eq("Original37 original inventory archive",inventory?.archive,custody?.archive);
 ok("Original37 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD37_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD37_FRESH_CACHE_V1");
 eq("Original37 whole prior59 rows",b?.restored_original_cache,restored);
 eq("Original37 cached prior59 rows",k?.restored_rows,restored);
 eq("Original37 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original37 exact entered indices",b?.results?.map(x=>x.index),Array.from({length:18},(_,j)=>j));
 eq("Original37 exact entered outcomes",b?.results?.map(x=>x.status),Array(18).fill("PASS"));
 eq("Original37 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[]);
 eq("Original37 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original37 measured invocation counts retained",b?.source_compiler_invocations===18&&b?.new_guard_source_compiler_invocations===18&&b?.imported_type_audit_compiler_invocations===18&&b?.imported_type_audit_results?.length===18&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original37 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original37 no legacy rebuild rows",k?.rows,[]);
 eq("Original37 exact eighteen fresh original objects",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD37_SOURCE_BUILD"}})));
 eq("Original37 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original37 unique original paths",originalMembers.size===699);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original37 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ap.inherited_snapshot_fields){
  eq("Original37 batch unchanged "+name,b?.[name],P[name]);eq("Original37 cache unchanged "+name,k?.[name],P[name]);
 }
 ok("Original37 complete copied scope",ap.providers.length===18&&ap.original_targets.length===18&&ap.providers.reduce((n,p)=>n+p.public_type_count,0)===70&&ap.providers.reduce((n,p)=>n+p.ordered_audits.length,0)===57);
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original37 copied record "+p.module,r,expected);
  const object=await bytes(p.retained_path,p.object),source=await bytes(ap.source_paths[j],p.source),driver=await bytes(ap.driver_paths[j],p.driver);
  const ev={};for(const [name,entry]of Object.entries(ap.evidence[j]))ev[name]=await bytes(entry.path,entry.pin);
  let consumed0=null,started0=null,source0=null,qualified0=null,type0=null,entry0=null;
  try{
   if(ev.consumed)consumed0=JSON.parse(decodeUtf8Strict(ev.consumed));
   if(ev.started)started0=JSON.parse(decodeUtf8Strict(ev.started));
   if(ev.source_receipt)source0=JSON.parse(decodeUtf8Strict(ev.source_receipt));
   if(ev.qualified_receipt)qualified0=JSON.parse(decodeUtf8Strict(ev.qualified_receipt));
   if(ev.type_receipt)type0=JSON.parse(decodeUtf8Strict(ev.type_receipt));
   if(ev.type_entry)entry0=JSON.parse(decodeUtf8Strict(ev.type_entry));
  }catch(e){ok("Original37 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original37 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original37 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original37 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original37 qualified receipt "+p.module,qualified0,b?.results?.find(x=>x.index===p.original_index));
  eq("Original37 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original37 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original37 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original37 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original37 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original37 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original37 exact source identity "+p.module,source0?.source,p.source);eq("Original37 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original37 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original37 source limits "+p.module,source0?.limits,P.limits);eq("Original37 type limits "+p.module,type0?.limits,P.limits);
  ok("Original37 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original37 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original37 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original37 unchanged qualification and no new credit "+p.module,p.index===59+j&&p.original_index===j&&admitted?.index===p.original_index&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===ap.original_targets[j]?.public_type_count&&equal(p.ordered_audits,ap.original_targets[j]?.audits)&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original37 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original37 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original37 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original37 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original37 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original37 "+label+" "+p.module));}
  ok("Original37 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original37 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The original37 object fully retained and emitted",cloudInventory.adopted_guard37_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly77 prior providers after eighteen original37 copies",restored.length===77&&ready.size===77);
 notes.push("The eighteen additional original37 objects, their source and complete type-driver texts, exact original receipts and streams are read in full. They retain70 original full types and57 audits without new proof credit. Original source indices0..17 map to restoration indices59..76. The authenticated archive custody records one historical evidence recovery; the current copy and observer acquire no archive. None of these objects or evidence uses the original38 payload-omission shortcut.");
 }

