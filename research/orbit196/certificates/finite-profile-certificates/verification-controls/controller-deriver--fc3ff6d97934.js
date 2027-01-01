function deriveNative7Controller(old,manifest,H){
 let out=old;const edits=[];
 const one=(before,after,label)=>{const start=out.indexOf(before);if(start<0||out.indexOf(before,start+before.length)>=0)throw Error("Exact unique edit: "+label);edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);};
 const all=(before,after,label)=>{let pos=0;while(true){const start=out.indexOf(before,pos);if(start<0)break;edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);pos=start+after.length;}};
 all("finite196-native6","finite196-native7","Current run namespace and output paths");
 all("FINITE196_NATIVE6","FINITE196_NATIVE7","Current run schemas and control peer label");
 one('"""Copy109 existing qualified Lean4.19 providers; verify only seven frozen source and full-type pairs."""','"""Copy116 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""',"Current copy scope and explicit selected list");
 const oldManifest=old.match(/^MANIFEST_PIN=(.*)$/m)[0],oldCounts=old.match(/^EXPECTED_COUNTS=(.*)$/m)[0];
 one(oldManifest,"MANIFEST_PIN="+JSON.stringify(manifest.pin),"Frozen complete manifest identity");
 one(oldCounts,"EXPECTED_COUNTS="+JSON.stringify(manifest.data.counts),"Counts derived from selected source list");
 one("CURRENT_CONSUMED_COUNT=1010","CURRENT_CONSUMED_COUNT=1017","Latest exact exclusion count");
 one('len(current_providers["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        current_providers["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"]','len(current_providers["providers"]) == 109 and\n        current_providers["counts"]["total_object_bytes"] == 61307688',"Historical actual109 remains literal");
 one('current["count"] == CURRENT_CONSUMED_COUNT and\n        current["excluded_source_ids"] == current_ids and len(current_ids) == CURRENT_CONSUMED_COUNT,','current["count"] == 1010 and\n        current["excluded_source_ids"] == current_ids and len(current_ids) == 1010,',"Historical current1010 remains literal");
 const oldJoin='    require(current["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1010"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1010 exclusion set")\n    providers = current_providers["providers"]';
 one(oldJoin,manifest.authority_block,"Append actual Native6 adoption, exact116 table and current1017");
 one("COPIED_ACTUAL109_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL116_EXISTING_SCOPE_NO_REEXECUTION","Restored provider origin label");
 let forward=old;for(const e of edits){if(forward.slice(e.start_utf16,e.start_utf16+e.before.length)!==e.before)throw Error("forward "+e.index);forward=forward.slice(0,e.start_utf16)+e.after+forward.slice(e.start_utf16+e.before.length);}
 let reverse=out;for(const e of [...edits].reverse()){if(reverse.slice(e.start_utf16,e.start_utf16+e.after.length)!==e.after)throw Error("inverse "+e.index);reverse=reverse.slice(0,e.start_utf16)+e.before+reverse.slice(e.start_utf16+e.after.length);}
 if(forward!==out||reverse!==old)throw Error("whole inverse");
 return {source:out,edits,before:H.textPin(old),after:H.textPin(out),before_utf8:old,after_utf8:out,forward_exact:true,inverse_exact:true};
}