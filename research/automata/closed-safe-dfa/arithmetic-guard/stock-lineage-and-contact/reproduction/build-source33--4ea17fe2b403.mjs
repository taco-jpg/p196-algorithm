function buildObserver33Source(parentRaw,parentPlanPin,planPin,addedBlock){
let s=parentRaw;const regions=[];
function one(label,a,b){const i=s.indexOf(a);if(i<0||s.indexOf(a,i+1)>=0)throw Error(label);regions.push({label,start_utf16:i,before:a,after:b});s=s.slice(0,i)+b+s.slice(i+a.length);}
function all(label,a,b,n){if(s.split(a).length-1!==n)throw Error(label);for(let j=0;j<n;j++){const i=s.indexOf(a);regions.push({label:label+" "+j,start_utf16:i,before:a,after:b});s=s.slice(0,i)+b+s.slice(i+a.length);}}
one("export","async function observeOriginalGuard32(","async function observeOriginalGuard33(");
one("plan pin"," const pp="+JSON.stringify(parentPlanPin)+";"," const pp="+JSON.stringify(planPin)+";");
one("report schema","P196_GUARD32_RESULT_OBSERVER_REPORT_V1","P196_GUARD33_RESULT_OBSERVER_REPORT_V1");
one("input schema","P196_GUARD32_ORIGINAL_RESULT_INPUT_V1","P196_GUARD33_ORIGINAL_RESULT_INPUT_V1");
one("manifest count label","Current manifest exact947 consumption context","Current manifest exact953 consumption context");
one("authority count label","Current authority exact947 consumption context","Current authority exact953 consumption context");
const h=' eq("Current authority exact original31 admission snapshot",authority.guard31_consumption_snapshot,P.guard31_consumption_snapshot);';
one("current32 snapshot",h,h+'\n eq("Current manifest exact original32 admission snapshot",m.guard32_consumption_snapshot,P.guard32_consumption_snapshot);\n eq("Current authority exact original32 admission snapshot",authority.guard32_consumption_snapshot,P.guard32_consumption_snapshot);');
const f='  adopted_guard31_descriptor:m.adopted_guard31_descriptor,';
one("input fields",f,f+'\n  guard32_consumption_snapshot:P.guard32_consumption_snapshot,\n  adopted_guard32_descriptor:m.adopted_guard32_descriptor,');
one("input54 count","  providers_to_copy:50,saved_git_providers_to_copy:50,first_carrier_provider_to_copy:0,","  providers_to_copy:54,saved_git_providers_to_copy:54,first_carrier_provider_to_copy:0,");
one("input bytes","  native_providers_to_copy:25,external_providers_to_copy:25,provider_object_bytes:35332896,","  native_providers_to_copy:29,external_providers_to_copy:25,provider_object_bytes:37465576,");
one("input sources","  new_external_archive_acquisitions_planned:0,new_sources:17,new_source_bytes:224038,","  new_external_archive_acquisitions_planned:0,new_sources:14,new_source_bytes:176833,");
one("input types","  new_full_public_types:89,new_ordered_source_audits:67,","  new_full_public_types:63,new_ordered_source_audits:49,");
one("input953","  excluded_previously_entered_or_qualified_source_ids:947,","  excluded_previously_entered_or_qualified_source_ids:953,");
one("current source path","/p196-original-guard32-","/p196-original-guard33-");
one("current source origin","ORIGINAL_GUARD32_SOURCE_BUILD","ORIGINAL_GUARD33_SOURCE_BUILD");
one("batch schema","P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD33_COMPLETE_BATCH_V1");
one("cache schema","P196_ORIGINAL_GUARD32_FRESH_CACHE_V1","P196_ORIGINAL_GUARD33_FRESH_CACHE_V1");
one("batch54 label","Batch exact50 original rows","Batch exact54 original rows");
one("fourteen partition","entered.length+uninvoked.length===17","entered.length+uninvoked.length===14");
one("native29 batch","batch.prior_fresh_objects_copied===25","batch.prior_fresh_objects_copied===29");
all("saved54 count","saved_git_objects_copied===50","saved_git_objects_copied===54",2);
one("cache54 ready","cache.prior_ready_object_count===50","cache.prior_ready_object_count===54");
one("cache54 copy","cache.copied_dependency_count===50","cache.copied_dependency_count===54");
one("cache29 native","cache.native_objects_copied===25","cache.native_objects_copied===29");
one("cache bytes","cache.required_prior_object_bytes===35332896","cache.required_prior_object_bytes===37465576");
one("batch saved54 label","Batch exact saved50 originals","Batch exact saved54 originals");
one("cache saved54 label","Cache exact saved50 originals","Cache exact saved54 originals");
const p='   eq(label+" actual original31 Growth copy result",record.adopted_guard31_restore_result,addedResult31);';
one("batch cache new32 result",p,p+'\n   eq(label+" exact latest32 consumption",record.guard32_consumption_snapshot,P.guard32_consumption_snapshot);\n   eq(label+" exact original32 additive descriptor",record.adopted_guard32_descriptor,P.adopted_guard32.descriptor);\n   eq(label+" actual original32 four-object copy result",record.adopted_guard32_restore_result,addedResult32);');
one("four adopted32 reader"," const savedRestored=[...restored];",addedBlock+"\n const savedRestored=[...restored];");
return{source:s,regions};
}
