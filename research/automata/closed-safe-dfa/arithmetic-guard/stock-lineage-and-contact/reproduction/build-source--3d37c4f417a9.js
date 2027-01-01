function buildObserver32Source(parentRaw,parentPlanPin,planPin,addedBlock){
 let current=parentRaw;const regions=[];
 function one(label,before,after){
  const at=current.indexOf(before);
  if(at<0||current.indexOf(before,at+1)>=0)throw Error("Nonunique exact edit "+label);
  regions.push({label,start_utf16:at,before,after});
  current=current.slice(0,at)+after+current.slice(at+before.length);
 }
 function all(label,before,after,expected){
  const n=current.split(before).length-1;if(n!==expected)throw Error("Unexpected edit count "+label+" "+n);
  for(let j=0;j<expected;j++){
   const at=current.indexOf(before);
   regions.push({label:label+" "+j,start_utf16:at,before,after});
   current=current.slice(0,at)+after+current.slice(at+before.length);
  }
 }
 one("export name","async function observeOriginalGuard31(","async function observeOriginalGuard32(");
 one("immutable expected plan"," const pp="+JSON.stringify(parentPlanPin)+";"," const pp="+JSON.stringify(planPin)+";");
 one("current report schema","P196_GUARD31_RESULT_OBSERVER_REPORT_V1","P196_GUARD32_RESULT_OBSERVER_REPORT_V1");
 one("current input schema","P196_GUARD31_ORIGINAL_RESULT_INPUT_V1","P196_GUARD32_ORIGINAL_RESULT_INPUT_V1");
 one("current manifest consumption label","Current manifest exact945 consumption context","Current manifest exact947 consumption context");
 one("current authority consumption label","Current authority exact945 consumption context","Current authority exact947 consumption context");
 const historyJoin=' eq("Current authority exact original30 admission snapshot",authority.guard30_consumption_snapshot,P.guard30_consumption_snapshot);';
 one("current original31 snapshot controls",historyJoin,historyJoin+'\n eq("Current manifest exact original31 admission snapshot",m.guard31_consumption_snapshot,P.guard31_consumption_snapshot);\n eq("Current authority exact original31 admission snapshot",authority.guard31_consumption_snapshot,P.guard31_consumption_snapshot);');
 one("current input original31 fields",'  adopted_guard30_descriptor:m.adopted_guard30_descriptor,','  adopted_guard30_descriptor:m.adopted_guard30_descriptor,\n  guard31_consumption_snapshot:P.guard31_consumption_snapshot,\n  adopted_guard31_descriptor:m.adopted_guard31_descriptor,');
 one("current input50 counts","  providers_to_copy:49,saved_git_providers_to_copy:49,first_carrier_provider_to_copy:0,","  providers_to_copy:50,saved_git_providers_to_copy:50,first_carrier_provider_to_copy:0,");
 one("current input provider bytes","  native_providers_to_copy:24,external_providers_to_copy:25,provider_object_bytes:34788784,","  native_providers_to_copy:25,external_providers_to_copy:25,provider_object_bytes:35332896,");
 one("current seventeen source bytes","  new_external_archive_acquisitions_planned:0,new_sources:14,new_source_bytes:213148,","  new_external_archive_acquisitions_planned:0,new_sources:17,new_source_bytes:224038,");
 one("current type and audit totals","  new_full_public_types:89,new_ordered_source_audits:66,","  new_full_public_types:89,new_ordered_source_audits:67,");
 one("current consumption947","  excluded_previously_entered_or_qualified_source_ids:945,","  excluded_previously_entered_or_qualified_source_ids:947,");
 one("actual source output directory","/p196-original-guard31-","/p196-original-guard32-");
 one("actual fresh source origin","ORIGINAL_GUARD31_SOURCE_BUILD","ORIGINAL_GUARD32_SOURCE_BUILD");
 one("current batch schema","P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1");
 one("current cache schema","P196_ORIGINAL_GUARD31_FRESH_CACHE_V1","P196_ORIGINAL_GUARD32_FRESH_CACHE_V1");
 one("batch current50 rows","Batch exact49 original rows","Batch exact50 original rows");
 one("complete17 disposition count","entered.length+uninvoked.length===14","entered.length+uninvoked.length===17");
 one("batch current25 native rows","batch.prior_fresh_objects_copied===24","batch.prior_fresh_objects_copied===25");
 all("current50 saved count","saved_git_objects_copied===49","saved_git_objects_copied===50",2);
 one("cache current50 ready count","cache.prior_ready_object_count===49","cache.prior_ready_object_count===50");
 one("cache current50 copied count","cache.copied_dependency_count===49","cache.copied_dependency_count===50");
 one("cache current25 native count","cache.native_objects_copied===24","cache.native_objects_copied===25");
 one("cache current provider bytes","cache.required_prior_object_bytes===34788784","cache.required_prior_object_bytes===35332896");
 one("batch saved50 label","Batch exact saved49 originals","Batch exact saved50 originals");
 one("cache saved50 label","Cache exact saved49 originals","Cache exact saved50 originals");
 const prior='   eq(label+" actual original30 two-object copy result",record.adopted_guard30_restore_result,addedResult30);';
 one("batch cache original31 copy joins",prior,prior+'\n   eq(label+" exact latest31 consumption",record.guard31_consumption_snapshot,P.guard31_consumption_snapshot);\n   eq(label+" exact original31 additive descriptor",record.adopted_guard31_descriptor,P.adopted_guard31.descriptor);\n   eq(label+" actual original31 Growth copy result",record.adopted_guard31_restore_result,addedResult31);');
 one("one admitted original31 Growth reader"," const savedRestored=[...restored];",addedBlock+"\n const savedRestored=[...restored];");
 return {source:current,regions};
}