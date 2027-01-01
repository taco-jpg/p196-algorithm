
function buildObserver31Source(parentRaw,parentPin,planPin,addedBlock){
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
 one("export name","async function observeOriginalGuard30(","async function observeOriginalGuard31(");
 one("immutable expected plan"," const pp="+JSON.stringify(parentPin)+";"," const pp="+JSON.stringify(planPin)+";");
 one("current report schema","P196_GUARD30_RESULT_OBSERVER_REPORT_V1","P196_GUARD31_RESULT_OBSERVER_REPORT_V1");
 one("current input schema","P196_GUARD30_ORIGINAL_RESULT_INPUT_V1","P196_GUARD31_ORIGINAL_RESULT_INPUT_V1");
 one("current manifest consumption label","Current manifest exact941 consumption context","Current manifest exact945 consumption context");
 one("current authority consumption label","Current authority exact941 consumption context","Current authority exact945 consumption context");
 const historyJoin=' eq("Current authority exact original29 zero-admission snapshot",authority.guard29_consumption_snapshot,P.guard29_consumption_snapshot);';
 one("current actual30 snapshot controls",historyJoin,historyJoin+'\n eq("Current manifest exact original30 admission snapshot",m.guard30_consumption_snapshot,P.guard30_consumption_snapshot);\n eq("Current authority exact original30 admission snapshot",authority.guard30_consumption_snapshot,P.guard30_consumption_snapshot);');
 one("current input actual30 fields",'  guard29_consumption_snapshot:P.guard29_consumption_snapshot,','  guard29_consumption_snapshot:P.guard29_consumption_snapshot,\n  guard30_consumption_snapshot:P.guard30_consumption_snapshot,\n  adopted_guard30_descriptor:m.adopted_guard30_descriptor,');
 one("current input49 counts","  providers_to_copy:47,saved_git_providers_to_copy:47,first_carrier_provider_to_copy:0,","  providers_to_copy:49,saved_git_providers_to_copy:49,first_carrier_provider_to_copy:0,");
 one("current input provider bytes","  native_providers_to_copy:22,external_providers_to_copy:25,provider_object_bytes:34252224,","  native_providers_to_copy:24,external_providers_to_copy:25,provider_object_bytes:34788784,");
 one("current source byte total","  new_external_archive_acquisitions_planned:0,new_sources:14,new_source_bytes:200404,","  new_external_archive_acquisitions_planned:0,new_sources:14,new_source_bytes:213148,");
 one("current type and audit totals","  new_full_public_types:82,new_ordered_source_audits:65,","  new_full_public_types:89,new_ordered_source_audits:66,");
 one("current consumption945","  excluded_previously_entered_or_qualified_source_ids:941,","  excluded_previously_entered_or_qualified_source_ids:945,");
 one("actual source output directory","/p196-original-guard30-","/p196-original-guard31-");
 one("actual fresh source origin","ORIGINAL_GUARD30_SOURCE_BUILD","ORIGINAL_GUARD31_SOURCE_BUILD");
 one("current batch schema","P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1");
 one("current cache schema","P196_ORIGINAL_GUARD30_FRESH_CACHE_V1","P196_ORIGINAL_GUARD31_FRESH_CACHE_V1");
 one("batch current49 rows","Batch exact47 original rows","Batch exact49 original rows");
 one("batch current24 native rows","batch.prior_fresh_objects_copied===22","batch.prior_fresh_objects_copied===24");
 all("current49 saved count","saved_git_objects_copied===47","saved_git_objects_copied===49",2);
 one("cache current49 ready count","cache.prior_ready_object_count===47","cache.prior_ready_object_count===49");
 one("cache current49 copied count","cache.copied_dependency_count===47","cache.copied_dependency_count===49");
 one("cache current24 native count","cache.native_objects_copied===22","cache.native_objects_copied===24");
 one("cache current provider bytes","cache.required_prior_object_bytes===34252224","cache.required_prior_object_bytes===34788784");
 one("batch saved49 label","Batch exact saved47 originals","Batch exact saved49 originals");
 one("cache saved49 label","Cache exact saved47 originals","Cache exact saved49 originals");
 const prior='   eq(label+" exact latest29 zero-admission consumption",record.guard29_consumption_snapshot,P.guard29_consumption_snapshot);';
 one("batch cache actual30 copy joins",prior,prior+'\n   eq(label+" exact latest30 consumption",record.guard30_consumption_snapshot,P.guard30_consumption_snapshot);\n   eq(label+" exact original30 additive descriptor",record.adopted_guard30_descriptor,P.adopted_guard30.descriptor);\n   eq(label+" actual original30 two-object copy result",record.adopted_guard30_restore_result,addedResult30);');
 one("two admitted original30 object reader"," const savedRestored=[...restored];",addedBlock+"\n const savedRestored=[...restored];");
 return {source:current,regions};
}
