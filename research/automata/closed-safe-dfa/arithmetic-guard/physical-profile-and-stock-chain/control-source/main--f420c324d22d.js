function deriveGuard26Main(before){
 let s=before;const operations=[];
 const all=(a,b,label)=>{if(!s.includes(a))throw Error("Missing "+label);let p=0;while((p=s.indexOf(a,p))>=0){operations.push({offset_utf16:p,before:a,after:b,label});s=s.slice(0,p)+b+s.slice(p+a.length);p+=b.length;}};
 all("original-guard25-restored-cache-","original-guard26-restored-cache-","Current isolated import directory");
 all("P196_ORIGINAL_GUARD25_","P196_ORIGINAL_GUARD26_","Current batch/cache schemas");
 all("ORIGINAL_GUARD25_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD","Only fresh current result origin");
 all("    ready,restored=restore_saved38(m,imports)\n","    ready,restored=restore_saved38(m,imports)\n    adopted25=restore_adopted_guard25(m,imports,ready,restored)\n","Append one exact accepted object before native entry");
 all("len(ready)==len(restored)==38 and len(saved_restored)==38","len(ready)==len(restored)==39 and len(saved_restored)==39","Exact saved39 count");
 all("len(native_restored)==13","len(native_restored)==14","Fourteen native-scoped copied objects");
 all("==29677440","==30611144","Exact saved39 object bytes");
 all("Exactly38 already-qualified originals","Exactly39 already-qualified originals","Current copy scope label");
 all('len(results)+len(uninvoked)==7','len(results)+len(uninvoked)==6',"Complete six-source partition");
 all('"prior_ready_object_count":38','"prior_ready_object_count":39',"Prior ready count");
 all('"copied_dependency_count":38,"native_objects_copied":13','"copied_dependency_count":39,"native_objects_copied":14',"Copied native totals");
 all('"saved_git_objects_copied":38','"saved_git_objects_copied":39',"All saved Git objects");
 all('"required_prior_object_bytes":29677440','"required_prior_object_bytes":30611144',"Cache byte total");
 all('        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],\n',
 '        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],\n        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],\n        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],\n        "adopted_guard25_restore_result":adopted25,\n',"Explicit separate original25 restoration authority");
 all("return 0 if len(results)==7","return 0 if len(results)==6","Success requires all six accepted current results");
 return{source:s,operations};
}
