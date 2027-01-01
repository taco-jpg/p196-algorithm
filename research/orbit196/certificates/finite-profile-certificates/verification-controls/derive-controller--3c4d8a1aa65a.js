function deriveFinite196Native6Controller(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H(),old=load("finite196_native5_controller_raw");
 let source=old;const regions=[];
 const replace=(before,after,name)=>{const offset_utf16=source.indexOf(before);if(offset_utf16<0||source.indexOf(before,offset_utf16+1)>=0)throw Error("Unique replacement "+name);regions.push({name,offset_utf16,before,after});source=source.slice(0,offset_utf16)+after+source.slice(offset_utf16+before.length);};
 const replaceAll=(before,after,name)=>{const n=source.split(before).length-1;if(!n)throw Error(name);regions.push({name,global:true,before,after,occurrences:n});source=source.replaceAll(before,after);};
 replaceAll("finite196-native5","finite196-native6","fresh execution namespace");
 replaceAll("FINITE196_NATIVE5","FINITE196_NATIVE6","fresh receipt schema namespace");
 replace("MANIFEST_PIN="+JSON.stringify(load("finite196_native5_manifest_pin")),"MANIFEST_PIN="+JSON.stringify(load("finite196_native6_manifest_pin")),"fresh immutable manifest");
 replace("EXPECTED_COUNTS="+JSON.stringify(load("native5_expected_counts")),"EXPECTED_COUNTS="+JSON.stringify(load("native6_expected_counts")),"fresh source byte count");
 replace("CURRENT_CONSUMED_COUNT=1006","CURRENT_CONSUMED_COUNT=1010","actual four Native5 identities consumed");
 replace('OFFICIAL_SDK_MODULES=("Std","Lean")','OFFICIAL_SDK_MODULES=("Std","Lean","Lean.Elab.Tactic.Omega")',"exact official Lean4.19 Omega module");
 replace('    require(m["runtime"] == EXPECTED_RUNTIME, "Same official Lean4.19 runtime")','    require(m["runtime"] == EXPECTED_RUNTIME, "Same official Lean4.19 runtime")\n    require(m["official_sdk_modules"] == list(OFFICIAL_SDK_MODULES),\n        "Exact reviewed official SDK modules")',"manifest SDK identity");
 replace('len(mounted["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        mounted["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and','len(mounted["providers"]) == 106 and\n        mounted["counts"]["total_object_bytes"] == 60504424 and',"literal historical106 extent");
 const start=source.indexOf('    previous = json.loads(get_blob(m["baseline"]["current1006"]))'),marker='    providers = mounted["providers"]',end=source.indexOf(marker,start)+marker.length;
 if(start<0||end<marker.length)throw Error("current authority region");
 const before=source.slice(start,end),cut=before.indexOf('    require(previous["excluded_source_ids"] ==\n');if(cut<0)throw Error("prior consumption boundary");
 const prefix=before.slice(0,cut).replaceAll("CURRENT_CONSUMED_COUNT","1006");
 replace(before,prefix+load("finite196_native6_admission_block_raw"),"retained prior consumption and actual109/current1010");
 replace('"""Copy106 existing qualified Lean4.19 providers; verify only the frozen fresh sources and full types."""','"""Copy109 existing qualified Lean4.19 providers; verify only seven frozen source and full-type pairs."""',"current batch description");
 replace('"COPIED_QUALIFIED106_EXISTING_SCOPE_NO_REEXECUTION"','"COPIED_ACTUAL109_EXISTING_SCOPE_NO_REEXECUTION"',"current copied provider origin");
 return{source,inverse:{schema:"P196_FINITE196_NATIVE6_COMPLETE_CONTROLLER_INVERSE_V1",before:load("finite196_native5_controller_pin"),after:H.textPin(source),before_full_utf8:old,after_full_utf8:source,regions,qualification:"Current identities/counts, exact official Omega import, and verified109/current1010 authorities only. Source/type/runtime/axiom procedures remain literal; no old proof execution."}};
}
