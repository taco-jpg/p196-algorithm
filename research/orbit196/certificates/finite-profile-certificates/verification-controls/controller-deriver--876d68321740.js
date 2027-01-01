function deriveNative10Controller(old,manifest,H){
 let out=old;const edits=[];
 const one=(before,after,label)=>{const start=out.indexOf(before);if(start<0||out.indexOf(before,start+before.length)>=0)throw Error("Exact unique edit: "+label);edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);};
 const all=(before,after,label)=>{let pos=0;while(true){const start=out.indexOf(before,pos);if(start<0)break;edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);pos=start+after.length;}};
 all("finite196-native9","finite196-native10","Current run namespace and output paths");
 all("FINITE196_NATIVE9","FINITE196_NATIVE10","Current run schemas and exact control peer label");
 one('"""Copy121 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""','"""Copy124 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""',"Current admitted provider copy scope");
 one(old.match(/^MANIFEST_PIN=(.*)$/m)[0],"MANIFEST_PIN="+JSON.stringify(manifest.pin),"Frozen exact manifest identity");
 one(old.match(/^EXPECTED_COUNTS=(.*)$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(manifest.data.counts),"Exact selected source-derived counts");
 one("CURRENT_CONSUMED_COUNT=1025","CURRENT_CONSUMED_COUNT=1029","Latest exact exclusion count");
 one('len(providers9["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers9["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"]','len(providers9["providers"]) == 121 and\n        providers9["counts"]["total_object_bytes"] == 68510632',"Historical Native8 actual121 scope remains literal");
 one('current9["count"] == CURRENT_CONSUMED_COUNT and\n        current9["excluded_source_ids"] == ids9 and\n        len(set(ids9)) == CURRENT_CONSUMED_COUNT,','current9["count"] == 1025 and\n        current9["excluded_source_ids"] == ids9 and\n        len(set(ids9)) == 1025,',"Historical current1025 remains literal");
 const oldJoin='    require(current9["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1025"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1025 exclusion set")\n    providers = providers9["providers"]';
 one(oldJoin,manifest.authority_block,"Append actual Native9 complete partition, exact124 and current1029");
 one("COPIED_ACTUAL121_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL124_EXISTING_SCOPE_NO_REEXECUTION","Current copied-provider origin label");
 let f=old;for(const e of edits){if(f.slice(e.start_utf16,e.start_utf16+e.before.length)!==e.before)throw Error("forward "+e.index);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
 let r=out;for(const e of [...edits].reverse()){if(r.slice(e.start_utf16,e.start_utf16+e.after.length)!==e.after)throw Error("inverse "+e.index);r=r.slice(0,e.start_utf16)+e.before+r.slice(e.start_utf16+e.after.length);}
 if(f!==out||r!==old)throw Error("whole inverse");
 return{source:out,edits,before:H.textPin(old),after:H.textPin(out),before_utf8:old,after_utf8:out,forward_exact:true,inverse_exact:true};
}