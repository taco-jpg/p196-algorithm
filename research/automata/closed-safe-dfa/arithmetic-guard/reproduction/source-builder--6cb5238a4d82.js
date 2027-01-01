function buildObserver37Source(parent,oldPlanPin,newPlanPin,addedReader){
 let source=parent;const regions=[];
 function edit(before,after,label){const at=source.indexOf(before);if(at<0||source.indexOf(before,at+before.length)>=0)throw Error("Exact unique observer edit: "+label);regions.push({offset_utf16:at,before,after,label});source=source.slice(0,at)+after+source.slice(at+before.length);}
 function every(before,after,label){let start=0,n=0;while(true){const at=source.indexOf(before,start);if(at<0)break;regions.push({offset_utf16:at,before,after,label});source=source.slice(0,at)+after+source.slice(at+before.length);start=at+after.length;n++;}if(!n)throw Error("Missing current observer label "+before);}
 edit(" const pp="+JSON.stringify(oldPlanPin)+";"," const pp="+JSON.stringify(newPlanPin)+";","exact immutable plan");
 every("Guard36","Guard37","current exported function");
 every("GUARD36","GUARD37","current input/report/batch/cache/origin schema");
 every("guard36-","guard37-","current native output directory");
 every("Current36","Current37","current evidence qualification");
 edit('eq("Historical35 unchanged current960 context",closed35.unchanged_consumption_context,P.current_consumption_context);','eq("Historical35 unchanged current960 context",closed35.unchanged_consumption_context,h35.current_consumption_context);',"historical35 retains original960");
 edit('eq("Historical35 exact19 unentered source and driver identities",closed35.unentered_selected_sources,\n   P.targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver.source,\n     status:"NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"})));','eq("Historical35 exact19 unentered source and driver identities",closed35.unentered_selected_sources,h35.unentered_selected_sources);',"historical35 retains original19 identities");
 edit('eq("Current manifest exact960 consumption context"','eq("Current manifest exact962 consumption context"',"current manifest context label");
 edit('eq("Current authority exact960 consumption context"','eq("Current authority exact962 consumption context"',"current authority context label");
 const snapshot=' eq("Current authority exact original34 admission snapshot",authority.guard34_consumption_snapshot,P.guard34_consumption_snapshot);\n';
 edit(snapshot,snapshot+' eq("Current manifest exact original36 admission snapshot",m.guard36_consumption_snapshot,P.guard36_consumption_snapshot);\n eq("Current authority exact original36 admission snapshot",authority.guard36_consumption_snapshot,P.guard36_consumption_snapshot);\n',"new all-eight current36 snapshot");
 edit(" eq(\"Current authority exact original36 admission snapshot\",authority.guard36_consumption_snapshot,P.guard36_consumption_snapshot);\n"," eq(\"Current authority exact original36 admission snapshot\",authority.guard36_consumption_snapshot,P.guard36_consumption_snapshot);\n eq(\"Current manifest historical original36 manifest\",m.historical_original36_manifest,P.historical_original36_manifest);\n eq(\"Current authority historical original36 manifest\",authority.historical_original36_manifest,P.historical_original36_manifest);\n","historical original36 manifest anchor");
 const input='  guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot,\n';
 edit(input,input+'  guard36_consumption_snapshot:P.guard36_consumption_snapshot,\n  adopted_guard36_descriptor:m.adopted_guard36_descriptor,\n  historical_original36_manifest:P.historical_original36_manifest,\n',"new INPUTS_VERIFIED fields");
 edit('  providers_to_copy:58,saved_git_providers_to_copy:58,first_carrier_provider_to_copy:0,\n  native_providers_to_copy:33,external_providers_to_copy:25,provider_object_bytes:38653904,\n  new_external_archive_acquisitions_planned:0,new_sources:19,new_source_bytes:232310,\n  new_full_public_types:75,new_ordered_source_audits:61,\n  excluded_previously_entered_or_qualified_source_ids:960,','  providers_to_copy:59,saved_git_providers_to_copy:59,first_carrier_provider_to_copy:0,\n  native_providers_to_copy:34,external_providers_to_copy:25,provider_object_bytes:38932776,\n  new_external_archive_acquisitions_planned:0,new_sources:18,new_source_bytes:222415,\n  new_full_public_types:70,new_ordered_source_audits:57,\n  excluded_previously_entered_or_qualified_source_ids:962,',"exact current37 input counts");
 edit(' const savedRestored=[...restored];',addedReader+'\n\n const savedRestored=[...restored];',"insert one exact original36 copy reader");
 edit('eq("Batch exact58 original rows"','eq("Batch exact59 original rows"',"current batch row count label");
 edit('entered.length+uninvoked.length===19','entered.length+uninvoked.length===18',"complete eighteen-source partition");
 edit('batch.prior_fresh_objects_copied===33','batch.prior_fresh_objects_copied===34',"current native copy count");
 edit('batch.saved_git_objects_copied===58','batch.saved_git_objects_copied===59',"current total copy count");
 edit('cache.prior_ready_object_count===58&&cache.copied_dependency_count===58&&cache.native_objects_copied===33','cache.prior_ready_object_count===59&&cache.copied_dependency_count===59&&cache.native_objects_copied===34',"current cache counts");
 edit('cache.required_prior_object_bytes===38653904&&cache.saved_git_objects_copied===58','cache.required_prior_object_bytes===38932776&&cache.saved_git_objects_copied===59',"current cache bytes");
 edit('eq("Batch exact saved58 originals"','eq("Batch exact saved59 originals"',"current batch saved label");
 edit('eq("Cache exact saved58 originals"','eq("Cache exact saved59 originals"',"current cache saved label");
 const joined='   eq(label+" actual original34 four-object copy result",record.adopted_guard34_restore_result,addedResult34);\n';
 edit(joined,joined+'   eq(label+" exact latest36 consumption",record.guard36_consumption_snapshot,P.guard36_consumption_snapshot);\n   eq(label+" exact original36 additive descriptor",record.adopted_guard36_descriptor,P.adopted_guard36.descriptor);\n   eq(label+" actual original36 one-object copy result",record.adopted_guard36_restore_result,addedResult36);\n',"new BATCH/cache original36 result joins");
 return {source,regions,whole_before:parent,whole_after:source};
}
