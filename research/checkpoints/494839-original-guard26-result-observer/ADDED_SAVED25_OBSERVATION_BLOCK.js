 const ap=P.adopted_guard25,additionalBefore=findings.length;
 const addedDescriptor=await json(ap.descriptor_path,ap.descriptor);
 const addedRecord=await json(ap.restore_receipt_path,null,false);
 const addedResult=await json(ap.result_path,null,false);
 eq("Exact added saved-object descriptor",addedDescriptor&&addedDescriptor.provider,ap.provider);
 eq("Exact added restore record",addedRecord,ap.expected_restore_record);
 eq("Exact separate original25 copy result",addedResult,ap.expected_result);
 const addedObject=await bytes(ap.retained.path,ap.retained.pin);
 await bytes(ap.source_path,ap.provider.source);await bytes(ap.driver_path,ap.provider.driver);
 const oldDocs={};for(const [name,r]of Object.entries(ap.authorities))oldDocs[name]=await json(r.path,r.pin);
 const oldEvidence={};for(const [name,r]of Object.entries(ap.evidence))oldEvidence[name]=await bytes(r.path,r.pin);
 let oldQualified=null,oldSource=null,oldType=null,oldConsumed=null;
 try{
  if(oldEvidence.qualified_receipt)oldQualified=JSON.parse(decodeUtf8Strict(oldEvidence.qualified_receipt));
  if(oldEvidence.source_receipt)oldSource=JSON.parse(decodeUtf8Strict(oldEvidence.source_receipt));
  if(oldEvidence.type_receipt)oldType=JSON.parse(decodeUtf8Strict(oldEvidence.type_receipt));
  if(oldEvidence.consumed)oldConsumed=JSON.parse(decodeUtf8Strict(oldEvidence.consumed));
 }catch(e){ok("Original25 preserved receipt JSON",false);}
 const admitted=oldDocs.adoption?.source_and_type_admissions?.[0];
 if(admitted)eq("Exact original25 full qualification row",textPin(canonical(admitted)+"\n"),ap.provider.qualification.whole_row_digest);
 else ok("Original25 admitted row exists",false);
 ok("Original25 admission scope",oldDocs.adoption?.status==="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED"&&oldDocs.adoption?.source_and_type_admissions?.length===1&&oldDocs.adoption?.provider_recompilations===0);
 eq("Original25 whole qualified source0",oldQualified,oldDocs.batch?.results?.[0]);
 eq("Original25 whole prior38 rows",oldDocs.batch?.restored_original_cache,restored);
 eq("Original25 cached prior38 rows",oldDocs.cache?.restored_rows,restored);
 ok("Original source0 qualified source and imported type PASS",oldQualified?.status==="PASS"&&oldQualified?.usable_fresh_object===true&&oldSource?.status==="PASS"&&oldSource?.exit_code===0&&oldType?.status==="PASS"&&oldType?.exit_code===0&&oldType?.public_type_count===10);
 eq("Original qualification retains complete source receipt",oldQualified?.original,oldSource);
 eq("Original qualification retains complete type receipt",oldQualified?.imported_type_audit,oldType);
 eq("Original source0 exact copied source",oldSource?.source,ap.provider.source);
 eq("Original source0 exact copied object",oldSource?.candidate_object,ap.provider.object);
 eq("Original source0 exact full-type driver",oldType?.source,ap.provider.driver);
 eq("Original consumed source target",oldConsumed?.target?.source,ap.provider.source);
 eq("Original runtime preserved",oldDocs.runtime,{archive:P.runtime.archive,executable:P.runtime.executable,hydration_receipt:P.runtime.hydration_pin,version_from_original:P.runtime.version,version_probe_invocations:0});
 if(oldEvidence.source_stdout){const r=audits(oldEvidence.source_stdout,ap.provider.ordered_audits,"Preserved original25 source");eq("Original clean source audit report",oldSource?.printed_axioms,r);}
 if(oldEvidence.type_stdout){const r=audits(oldEvidence.type_stdout,ap.provider.ordered_audits,"Preserved original25 types");eq("Original clean type audit report",oldType?.printed_axioms,r);}
 eq("Final inventory exact added retained object",cloudInventory.adopted_guard25_saved_object,{...ap.retained,retained:true,fully_emitted:true,copy_result:verified.get(ap.result_path),complete:true});
 ok("Added saved object is never an omission witness",!priorWitnesses.has(ap.retained.path)&&!expectedPrior.some(r=>r.path===ap.retained.path));
 if(addedRecord)restored.push(addedRecord);
 if(addedObject!==null&&findings.length===additionalBefore)ready.add(ap.provider.module);
 ok("Exactly39 prior objects after separate copy",ready.size===39&&restored.length===39);
 notes.push("The additional RunPairing object is an exact original25 source/type-qualified object. Its bytes and provenance are read in full; it receives no new theorem or public-type credit and is never a current source entry. Only the original38 payload paths may use omission witnesses.");
