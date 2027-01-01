function buildObserver36Source(parent,planPin,historyBlock){
 let raw=parent;const regions=[];
 const replace=(label,before,after)=>{const offset=raw.indexOf(before);if(offset<0||raw.indexOf(before,offset+before.length)>=0)throw Error("Expected unique "+label);regions.push({label,offset,before,after});raw=raw.slice(0,offset)+after+raw.slice(offset+before.length);};
 replace("current entry","async function observeOriginalGuard35(","async function observeOriginalGuard36(");
 const beforePlan=raw.split("\n").find(s=>s.startsWith(" const pp="));
 replace("immutable current plan",beforePlan," const pp="+JSON.stringify(planPin)+";");
 replace("report schema",'schema:"P196_GUARD35_RESULT_OBSERVER_REPORT_V1"','schema:"P196_GUARD36_RESULT_OBSERVER_REPORT_V1"');
 replace("input schema",'input.schema==="P196_GUARD35_ORIGINAL_RESULT_INPUT_V1"','input.schema==="P196_GUARD36_ORIGINAL_RESULT_INPUT_V1"');
 replace("current source output path",'"/p196-original-guard35-"','"/p196-original-guard36-"');
 replace("current fresh origin",'origin:"ORIGINAL_GUARD35_SOURCE_BUILD"','origin:"ORIGINAL_GUARD36_SOURCE_BUILD"');
 replace("current batch schema",'batch.schema==="P196_ORIGINAL_GUARD35_COMPLETE_BATCH_V1"','batch.schema==="P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1"');
 replace("current cache schema",'cache.schema==="P196_ORIGINAL_GUARD35_FRESH_CACHE_V1"','cache.schema==="P196_ORIGINAL_GUARD36_FRESH_CACHE_V1"');
 replace("historical35 pre-entry record reader",' const inputBefore=findings.length,iv=await json(P.current_inputs_verified.path);',historyBlock+' const inputBefore=findings.length,iv=await json(P.current_inputs_verified.path);');
 replace("current input exact historical35 snapshot",'  guard34_consumption_snapshot:P.guard34_consumption_snapshot,\n','  guard34_consumption_snapshot:P.guard34_consumption_snapshot,\n  guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot,\n');
 return{raw,regions};
}
