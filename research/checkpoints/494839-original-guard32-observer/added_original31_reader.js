
 let addedResult31=null;
 {
 const ap=P.adopted_guard31,additionalBefore=findings.length;
 const descriptor=await json(ap.descriptor_path,ap.descriptor);
 eq("Exact original31 added-provider descriptor",descriptor?.providers,ap.providers);
 eq("Exact original31 target and partition authority",descriptor&&{targets:descriptor.original_targets,partition:descriptor.original_partition,manifest:descriptor.original_manifest},{targets:ap.original_targets,partition:ap.original_partition,manifest:ap.original_manifest});
 addedResult31=await json(ap.result_path,null,false);
 eq("Exact one-object original31 copy result",addedResult31,ap.expected_result);
 const old={};for(const [name,r]of Object.entries(ap.authorities))old[name]=await json(r.path,r.pin);
 const adoption=old.adoption,custody=old.custody,inventory=old.inventory,b=old.batch,k=old.cache;
 ok("Original31 exact one-admission authority",adoption?.schema==="P196_GUARD31_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&adoption?.status==="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION"&&adoption?.comparisons===1658&&adoption?.findings?.length===0&&adoption?.original_provider_count===49&&adoption?.provider_count_after_admission===50&&adoption?.source_and_type_admissions?.length===1&&adoption?.rejected_sources?.length===1&&adoption?.consumed?.length===2&&adoption?.uninvoked?.length===12&&adoption?.provider_recompilations===0&&adoption?.new_external_archive_acquisitions===0&&adoption?.new_original_object_bytes===544112);
 eq("Original31 adoption custody",adoption?.custody,ap.authorities.custody.pin);
 eq("Original31 adoption inventory",adoption?.inventory,ap.authorities.inventory.pin);
 eq("Original31 adopted observer result",adoption?.observer_result,ap.observation);
 eq("Original31 adopted observer peer",adoption?.observer_peer,ap.observer_peer);
 eq("Original31 exact consumed partition",adoption?.consumed,ap.original_partition.consumed);
 eq("Original31 exact uninvoked identities",adoption?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original31 complete once-acquired custody",custody?.schema==="P196_GUARD31_ROOT_ORIGINAL_CUSTODY_V1"&&custody?.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION"&&custody?.root_authenticated_original_custody===true&&custody?.complete_output_inventory===true&&custody?.run_id===adoption?.origin?.run_id&&custody?.run_id===b?.run_id&&custody?.job_id===adoption?.origin?.job_id&&custody?.activation_commit===adoption?.origin?.activation_commit&&custody?.activation_commit===b?.head&&custody?.attempt===1&&adoption?.origin?.attempt===1&&b?.attempt===1);
 for(const name of ["inventory","batch","cache"])eq("Original31 custody "+name,custody?.[name],ap.authorities[name].pin);
 eq("Original31 original manifest",custody?.manifest,ap.original_manifest);
 zero("Original31 custody no original reacquisition",custody?.execution_facts||{},["original_endpoint_reacquisitions","original_run_reexecutions","artifact_archive_downloads","restored_provider_compiler_invocations"]);
 eq("Original31 complete inventory counts",inventory?.counts,{files:245,chunks:532,raw_bytes:12683917,binary_files:13});
 ok("Original31 complete unique member inventory",Array.isArray(inventory?.published_unique_blobs)&&inventory.published_unique_blobs.length===222&&inventory?.files?.length===245);
 ok("Original31 batch/cache schemas",b?.schema==="P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1"&&k?.schema==="P196_ORIGINAL_GUARD31_FRESH_CACHE_V1");
 eq("Original31 whole prior49 rows",b?.restored_original_cache,restored);
 eq("Original31 cached prior49 rows",k?.restored_rows,restored);
 eq("Original31 batch manifest",b?.manifest,ap.original_manifest);
 eq("Original31 exact entered indices",b?.results?.map(x=>x.index),[0,1]);
 eq("Original31 exact entered outcomes",b?.results?.map(x=>x.status),["PASS","REJECTED"]);
 eq("Original31 exact uninvoked indices",b?.uninvoked?.map(x=>x.index),[2,3,4,5,6,7,8,9,10,11,12,13]);
 eq("Original31 uninvoked sources",b?.uninvoked?.map(x=>x.source),ap.original_partition.uninvoked_sources);
 ok("Original31 measured invocation counts retained",b?.source_compiler_invocations===2&&b?.new_guard_source_compiler_invocations===2&&b?.imported_type_audit_compiler_invocations===1&&b?.restored_provider_compiler_invocations===0&&b?.dependency_cache_compiler_invocations===0);
 for(const [name,record]of [["batch",b],["cache",k]])zero("Original31 "+name+" zero prior replay",record||{},["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]);
 eq("Original31 no legacy rebuild rows",k?.rows,[]);
 eq("Original31 exact one fresh original object",k?.verified_new_guard_objects,ap.providers.map((p,j)=>({module:p.module,fresh:{source:p.source,object:p.object,index:j,origin:"ORIGINAL_GUARD31_SOURCE_BUILD"}})));
 eq("Original31 preserved runtime",old.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 const originalMembers=new Map((inventory?.files||[]).map(r=>[r.path,r.pin]));
 ok("Original31 unique original paths",originalMembers.size===245);
 for(const [path,name]of [["control_evidence/BATCH_RECEIPT.json","batch"],["control_evidence/FRESH_CACHE_MANIFEST.json","cache"],["control_evidence/RUNTIME.json","runtime"]])eq("Original31 control member "+path,originalMembers.get(path),ap.authorities[name].pin);
 for(const name of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","saved_affine_snapshot"]){
  eq("Original31 batch unchanged "+name,b?.[name],P[name]);eq("Original31 cache unchanged "+name,k?.[name],P[name]);
 }
 const sharedOK=findings.length===additionalBefore,retained=[];
 for(let j=0;j<ap.providers.length;j++){
  const p=ap.providers[j],prior=findings.length,expected=ap.expected_records[j],r=await json(ap.restore_receipt_paths[j],null,false);
  eq("Exact original31 copied record "+p.module,r,expected);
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
  }catch(e){ok("Original31 preserved receipt JSON "+p.module,false);}
  const admitted=adoption?.source_and_type_admissions?.[j];
  if(admitted)eq("Original31 complete qualification digest "+p.module,textPin(canonical(admitted)+"\n"),p.qualification.whole_row_digest);else ok("Original31 full qualification row "+p.module,false);
  for(const key of ["module","source","object","driver"])eq("Original31 admitted "+key+" "+p.module,admitted?.[key],p[key]);
  eq("Original31 qualified receipt "+p.module,qualified0,b?.results?.[j]);
  eq("Original31 qualified source receipt "+p.module,qualified0?.original,source0);
  eq("Original31 qualified full-type receipt "+p.module,qualified0?.imported_type_audit,type0);
  eq("Original31 imported receipt result "+p.module,type0,b?.imported_type_audit_results?.[j]);
  eq("Original31 consumed whole target "+p.module,consumed0?.target,ap.original_targets[j]);
  ok("Original31 one source entry "+p.module,consumed0?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed0?.reentry_allowed===false&&consumed0?.unknown_outcome_requires_preservation===true&&started0?.module===p.module&&equal(started0?.source,p.source)&&started0?.new_guard_source_compiler_invocations===1&&started0?.dependency_cache_compiler_invocations===0&&started0?.pid>0);
  ok("Original31 whole source/type PASS "+p.module,qualified0?.status==="PASS"&&qualified0?.usable_fresh_object===true&&source0?.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&source0?.status==="PASS"&&source0?.exit_code===0&&source0?.adoptable_object===true&&source0?.original_invocations===1&&source0?.new_guard_source_compiler_invocations===1&&source0?.dependency_cache_compiler_invocations===0&&source0?.historical_object_reused===false&&type0?.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&type0?.status==="PASS"&&type0?.exit_code===0&&type0?.public_type_count===p.public_type_count&&type0?.structure_field_count===0&&type0?.accepted_provider_source_invocations===0&&type0?.original_subject_proof_recompilations===0);
  eq("Original31 exact source identity "+p.module,source0?.source,p.source);eq("Original31 exact object identity "+p.module,source0?.candidate_object,p.object);eq("Original31 exact type driver "+p.module,type0?.source,p.driver);
  eq("Original31 source limits "+p.module,source0?.limits,P.limits);eq("Original31 type limits "+p.module,type0?.limits,P.limits);
  ok("Original31 exact type entry "+p.module,entry0?.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1"&&equal(entry0?.source,p.driver)&&equal(entry0?.command,type0?.command)&&equal(entry0?.limits,P.limits)&&entry0?.automatic_retry_allowed===false);
  eq("Original31 source audit-name scope "+p.module,admitted?.ordered_source_audits,p.ordered_audits);eq("Original31 type audit-name scope "+p.module,admitted?.ordered_type_audits,p.ordered_audits);
  ok("Original31 unchanged qualification and no new credit "+p.module,p.index===49+j&&p.original_index===j&&admitted?.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&admitted?.public_types===p.public_type_count&&p.public_type_count===13&&p.ordered_audits.length===11&&p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
  eq("Original31 admitted evidence locators "+p.module,admitted?.evidence,p.evidence);eq("Original31 original object member "+p.module,admitted?.object_member,p.original_object_member);
  for(const original of p.original_members)eq("Original31 original member "+original.path,originalMembers.get(original.path),original.pin);
  for(const [label,receipt]of [["source",source0],["type",type0]])for(const name of ["stdout","stderr"]){
   const raw=ev[label+"_"+name];if(raw){const q=bytesPin(raw),want=receipt?.[name];ok("Original31 receipt stream "+p.module+" "+label+" "+name,want&&q.bytes===want.bytes&&q.sha256===want.sha256&&(want.git_blob===undefined||q.git_blob===want.git_blob));}
  }
  for(const [label,receipt]of [["source",source0],["type",type0]])if(ev[label+"_stdout"]&&ev[label+"_stderr"]){const out=ev[label+"_stdout"],err=ev[label+"_stderr"],both=new Uint8Array(out.length+err.length);both.set(out);both.set(err,out.length);eq("Original31 clean ordered "+label+" audits "+p.module,receipt?.printed_axioms,audits(both,p.ordered_audits,"Preserved original31 "+label+" "+p.module));}
  ok("Original31 copied module dependency order "+p.module,!ready.has(p.module)&&p.imports.every(n=>ready.has(n)||P.official_sdk_modules.includes(n)));
  ok("Original31 objects never use omission witnesses "+p.module,!priorWitnesses.has(p.retained_path)&&!expectedPrior.some(x=>x.path===p.retained_path));
  retained.push({path:p.retained_path,pin:p.object,retained:true,fully_emitted:true});
  if(r)restored.push(r);
  if(sharedOK&&object!==null&&source!==null&&driver!==null&&findings.length===prior)ready.add(p.module);
 }
 eq("The original31 Growth object fully retained and emitted",cloudInventory.adopted_guard31_saved_objects,{objects:retained,copy_result:verified.get(ap.result_path),complete:true});
 ok("Exactly50 prior providers after one original31 Growth copy",restored.length===50&&ready.size===50);
 notes.push("The additional original31 Growth object, its source and complete type-driver text, exact original receipts and streams are read in full. It retains the original13 full types and11 audits without new proof credit, and never uses the original38 payload-omission shortcut.");
 }

