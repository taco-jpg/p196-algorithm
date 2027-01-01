function buildGuard35Observer(parentRaw,parentPlanPin,planPin,sourceBytes,added34Raw){
 if(!Number.isSafeInteger(sourceBytes)||sourceBytes<=0)throw Error("Exact current source-byte total required");
 let current=parentRaw;const regions=[];
 function edit(before,after,label){
  const at=current.indexOf(before);
  if(at<0||current.indexOf(before,at+before.length)!==-1)throw Error("Nonunique exact edit "+label);
  regions.push({label,offset:at,before,after});current=current.slice(0,at)+after+current.slice(at+before.length);
 }
 edit("async function observeOriginalGuard34(","async function observeOriginalGuard35(","current entry");
 edit(" const pp="+JSON.stringify(parentPlanPin)+";"," const pp="+JSON.stringify(planPin)+";","immutable current plan");
 edit('schema:"P196_GUARD34_RESULT_OBSERVER_REPORT_V1"','schema:"P196_GUARD35_RESULT_OBSERVER_REPORT_V1"',"report schema");
 edit('input.schema==="P196_GUARD34_ORIGINAL_RESULT_INPUT_V1"','input.schema==="P196_GUARD35_ORIGINAL_RESULT_INPUT_V1"',"input schema");
 edit('"Current manifest exact955 consumption context"','"Current manifest exact960 consumption context"',"current manifest count label");
 edit('"Current authority exact955 consumption context"','"Current authority exact960 consumption context"',"current authority count label");
 const inputSnapshot=' eq("Current authority exact original33 zero-admission snapshot",authority.guard33_consumption_snapshot,P.guard33_consumption_snapshot);';
 edit(inputSnapshot,inputSnapshot+'\n eq("Current manifest exact original34 admission snapshot",m.guard34_consumption_snapshot,P.guard34_consumption_snapshot);\n eq("Current authority exact original34 admission snapshot",authority.guard34_consumption_snapshot,P.guard34_consumption_snapshot);',"current original34 snapshot");
 const inputFields='  guard33_consumption_snapshot:P.guard33_consumption_snapshot,';
 edit(inputFields,inputFields+'\n  guard34_consumption_snapshot:P.guard34_consumption_snapshot,\n  adopted_guard34_descriptor:m.adopted_guard34_descriptor,',"current emitted input fields");
 edit('  providers_to_copy:54,saved_git_providers_to_copy:54,first_carrier_provider_to_copy:0,','  providers_to_copy:58,saved_git_providers_to_copy:58,first_carrier_provider_to_copy:0,',"copied provider count");
 edit('  native_providers_to_copy:29,external_providers_to_copy:25,provider_object_bytes:37465576,','  native_providers_to_copy:33,external_providers_to_copy:25,provider_object_bytes:38653904,',"native prior scope");
 edit('  new_external_archive_acquisitions_planned:0,new_sources:19,new_source_bytes:216161,','  new_external_archive_acquisitions_planned:0,new_sources:19,new_source_bytes:'+sourceBytes+',',"exact selected source bytes");
 edit('  new_full_public_types:75,new_ordered_source_audits:60,','  new_full_public_types:75,new_ordered_source_audits:61,',"current audit count");
 edit('  excluded_previously_entered_or_qualified_source_ids:955,','  excluded_previously_entered_or_qualified_source_ids:960,',"current consumed count");
 edit('"/p196-original-guard34-"','"/p196-original-guard35-"',"current process directory");
 edit('origin:"ORIGINAL_GUARD34_SOURCE_BUILD"','origin:"ORIGINAL_GUARD35_SOURCE_BUILD"',"fresh origin only");
 edit('batch.schema==="P196_ORIGINAL_GUARD34_COMPLETE_BATCH_V1"','batch.schema==="P196_ORIGINAL_GUARD35_COMPLETE_BATCH_V1"',"current batch schema");
 edit('"Batch exact54 original rows"','"Batch exact58 original rows"',"current restored label");
 edit('batch.prior_fresh_objects_copied===29','batch.prior_fresh_objects_copied===33',"current batch native count");
 edit('batch.saved_git_objects_copied===54','batch.saved_git_objects_copied===58',"current batch copied count");
 edit('cache.schema==="P196_ORIGINAL_GUARD34_FRESH_CACHE_V1"','cache.schema==="P196_ORIGINAL_GUARD35_FRESH_CACHE_V1"',"current cache schema");
 edit('cache.prior_ready_object_count===54&&cache.copied_dependency_count===54&&cache.native_objects_copied===29','cache.prior_ready_object_count===58&&cache.copied_dependency_count===58&&cache.native_objects_copied===33',"current cache count");
 edit('cache.required_prior_object_bytes===37465576&&cache.saved_git_objects_copied===54','cache.required_prior_object_bytes===38653904&&cache.saved_git_objects_copied===58',"current cache bytes");
 edit('"Batch exact saved54 originals"','"Batch exact saved58 originals"',"current batch saved label");
 edit('"Cache exact saved54 originals"','"Cache exact saved58 originals"',"current cache saved label");
 const tail='   eq(label+" exact original33 zero-admission consumption",record.guard33_consumption_snapshot,P.guard33_consumption_snapshot);';
 edit(tail,tail+'\n   eq(label+" exact latest34 consumption",record.guard34_consumption_snapshot,P.guard34_consumption_snapshot);\n   eq(label+" exact original34 additive descriptor",record.adopted_guard34_descriptor,P.adopted_guard34.descriptor);\n   eq(label+" actual original34 four-object copy result",record.adopted_guard34_restore_result,addedResult34);',"batch and cache Original34 copy binding");
 edit(' const savedRestored=[...restored];',added34Raw+' const savedRestored=[...restored];',"append exact Original34 copied-provider reader");
 let reverse=current;
 for(const r of [...regions].reverse()){
  if(reverse.slice(r.offset,r.offset+r.after.length)!==r.after)throw Error("Reverse region mismatch "+r.label);
  reverse=reverse.slice(0,r.offset)+r.before+reverse.slice(r.offset+r.after.length);
 }
 if(reverse!==parentRaw)throw Error("Whole inverse failed");
 return {raw:current,regions};
}
