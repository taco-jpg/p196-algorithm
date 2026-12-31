function deriveGuard26Observer(i){
 let s=i.before;const operations=[];
 const all=(a,b,label)=>{if(!s.includes(a))throw Error("Missing "+label);let p=0;while((p=s.indexOf(a,p))>=0){operations.push({offset_utf16:p,before:a,after:b,label});s=s.slice(0,p)+b+s.slice(p+a.length);p+=b.length;}};
 all("observeOriginalGuard25","observeOriginalGuard26","Current pure exported observer");
 all("P196_GUARD25_","P196_GUARD26_","Current input and report schemas");
 all("P196_ORIGINAL_GUARD25_","P196_ORIGINAL_GUARD26_","Current batch/cache schemas");
 all("ORIGINAL_GUARD25_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD","Current fresh-object origin");
 all("p196-original-guard25-","p196-original-guard26-","Current original output directory");
 all("entered.length+uninvoked.length===7","entered.length+uninvoked.length===6","Complete six-target partition");
 all("batch.prior_fresh_objects_copied===13","batch.prior_fresh_objects_copied===14","Fourteen copied native scopes");
 all("batch.saved_git_objects_copied===38","batch.saved_git_objects_copied===39","Batch saved39");
 all("cache.prior_ready_object_count===38","cache.prior_ready_object_count===39","Prior ready39");
 all("cache.copied_dependency_count===38","cache.copied_dependency_count===39","Copied39");
 all("cache.native_objects_copied===13","cache.native_objects_copied===14","Native14");
 all("cache.required_prior_object_bytes===29677440","cache.required_prior_object_bytes===30611144","Exact object bytes");
 all("cache.saved_git_objects_copied===38","cache.saved_git_objects_copied===39","Cache saved39");
 all("Batch exact saved38 originals","Batch exact saved39 originals","Batch aggregate label");
 all("Cache exact saved38 originals","Cache exact saved39 originals","Cache aggregate label");
 all(" const savedRestored=[...restored];",i.addition+"\n const savedRestored=[...restored];","One fully byte-read additional saved original before current source gates");
 all(' for(const [label,record] of [["Batch",batch],["Cache",cache]]){',
 ' for(const [label,record] of [["Batch",batch],["Cache",cache]]){\n   eq(label+" exact latest25 consumption",record.guard25_consumption_snapshot,P.guard25_consumption_snapshot);\n   eq(label+" exact additive descriptor",record.adopted_guard25_descriptor,P.adopted_guard25.descriptor);\n   eq(label+" actual additive copy result",record.adopted_guard25_restore_result,addedResult);',"Current aggregate exact provenance joins");
 const pp=s.match(/^ const pp=.*;$/m)[0];all(pp," const pp="+JSON.stringify(i.plan)+";","Exact immutable current plan");
 return{source:s,operations};
}
