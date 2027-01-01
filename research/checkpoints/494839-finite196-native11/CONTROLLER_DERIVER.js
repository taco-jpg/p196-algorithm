function deriveNative11Controller(old,manifest,H){
 let out=old;const edits=[];
 const one=(before,after,label)=>{const start=out.indexOf(before);if(start<0||out.indexOf(before,start+before.length)>=0)throw Error("Exact unique edit: "+label);edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);};
 const all=(before,after,label)=>{let pos=0;while(true){const start=out.indexOf(before,pos);if(start<0)break;edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);pos=start+after.length;}};
 all("finite196-native10","finite196-native11","Current run namespace and output paths");
 all("FINITE196_NATIVE10","FINITE196_NATIVE11","Current run schemas and exact control peer label");
 one('"""Copy124 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""','"""Copy127 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""',"Current admitted provider copy scope");
 one(old.match(/^MANIFEST_PIN=(.*)$/m)[0],"MANIFEST_PIN="+JSON.stringify(manifest.pin),"Frozen exact manifest identity");
 one(old.match(/^EXPECTED_COUNTS=(.*)$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(manifest.data.counts),"Exact selected source-derived counts");
 one("CURRENT_CONSUMED_COUNT=1029","CURRENT_CONSUMED_COUNT=1033","Latest exact exclusion count");
 one('len(providers10["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers10["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"]','len(providers10["providers"]) == 124 and\n        providers10["counts"]["total_object_bytes"] == 69517216',"Historical Native9 actual124 scope remains literal");
 one('current10["count"] == CURRENT_CONSUMED_COUNT and\n        current10["excluded_source_ids"] == ids10 and\n        len(set(ids10)) == CURRENT_CONSUMED_COUNT,','current10["count"] == 1029 and\n        current10["excluded_source_ids"] == ids10 and\n        len(set(ids10)) == 1029,',"Historical current1029 remains literal");
 const oldJoin='    require(current10["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1029"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1029 exclusion set")\n    providers = providers10["providers"]';
 one(oldJoin,manifest.authority_block,"Append actual Native10 complete partition, exact127 and current1033");
 one("COPIED_ACTUAL124_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL127_EXISTING_SCOPE_NO_REEXECUTION","Current copied-provider origin label");
 let f=old;for(const e of edits){if(f.slice(e.start_utf16,e.start_utf16+e.before.length)!==e.before)throw Error("forward "+e.index);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
 let r=out;for(const e of [...edits].reverse()){if(r.slice(e.start_utf16,e.start_utf16+e.after.length)!==e.after)throw Error("inverse "+e.index);r=r.slice(0,e.start_utf16)+e.before+r.slice(e.start_utf16+e.after.length);}
 if(f!==out||r!==old)throw Error("whole inverse");
 return{source:out,edits,before:H.textPin(old),after:H.textPin(out),before_utf8:old,after_utf8:out,forward_exact:true,inverse_exact:true};
}