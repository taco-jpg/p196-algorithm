function deriveGuard25Observer(parentRaw,parentPlanPin,currentPlanPin,H){
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&/^[0-9a-f]{64}$/.test(p.sha256);
 if(!valid(parentPlanPin)||!valid(currentPlanPin))throw Error("Complete exact plan pins required");
 let text=parentRaw;const operations=[];
 const one=(before,after,label)=>{const at=text.indexOf(before);if(at<0||text.indexOf(before,at+1)>=0)throw Error("Exact unique observer edit "+label);operations.push({offset_utf16:at,before,after,label});text=text.slice(0,at)+after+text.slice(at+before.length);};
 for(const [before,after,label]of [
 ["observeOriginalGuard24","observeOriginalGuard25","Current exported function"],
 ["P196_GUARD24_RESULT_OBSERVER_REPORT_V1","P196_GUARD25_RESULT_OBSERVER_REPORT_V1","Current observer report schema"],
 ["P196_GUARD24_ORIGINAL_RESULT_INPUT_V1","P196_GUARD25_ORIGINAL_RESULT_INPUT_V1","Current input schema"],
 ["/p196-original-guard24-","/p196-original-guard25-","Current output directory"],
 ["ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD","Current fresh object origin"],
 ["P196_ORIGINAL_GUARD24_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD25_COMPLETE_BATCH_V1","Current batch schema"],
 ["P196_ORIGINAL_GUARD24_FRESH_CACHE_V1","P196_ORIGINAL_GUARD25_FRESH_CACHE_V1","Current cache schema"],
 ["equal(batch.guard23_snapshot,P.guard23_snapshot)&&","equal(batch.guard23_snapshot,P.guard23_snapshot)&&equal(batch.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&","Separate actual24 batch linkage"],
 ["equal(cache.guard23_snapshot,P.guard23_snapshot)&&","equal(cache.guard23_snapshot,P.guard23_snapshot)&&equal(cache.guard24_consumption_snapshot,P.guard24_consumption_snapshot)&&","Separate actual24 cache linkage"],
 [" const pp="+JSON.stringify(parentPlanPin)+";"," const pp="+JSON.stringify(currentPlanPin)+";","Exact current immutable plan"]
 ])one(before,after,label);
 let reverse=text;for(const e of [...operations].reverse()){if(reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)!==e.after)throw Error("Reverse extent");reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}if(reverse!==parentRaw)throw Error("Whole reverse");
 const gate=s=>s.slice(s.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"'),s.indexOf(' ok("Batch exact origin/control identities"'));
 const preserved={whole_source_type_disposition:gate(text)===gate(parentRaw).replaceAll("p196-original-guard24-","p196-original-guard25-").replaceAll("ORIGINAL_GUARD24_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD"),restoration_schema_and_path:text.includes('json("RESTORED_GUARD23_SUBSET.json"')&&text.includes('schema:"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1"'),all_prior_restoration_readers:text.slice(text.indexOf(" const expectedCatalogue"),text.indexOf(' const failure=await'))===parentRaw.slice(parentRaw.indexOf(" const expectedCatalogue"),parentRaw.indexOf(' const failure=await'))};
 if(Object.values(preserved).some(x=>!x))throw Error("Literal reader boundary");
 return{source:text,inverse:{schema:"P196_GUARD25_PURE_OBSERVER_WHOLE_INVERSE_V1",parent:H.textPin(parentRaw),current:H.textPin(text),before_utf8:parentRaw,after_utf8:text,coordinate_system:"UTF16_SEQUENTIAL_INTERMEDIATE_OFFSETS",operations,preserved,forward_exact:true,reverse_exact:true,execution:0}};
}
