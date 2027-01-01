function deriveNative8Controller(old,manifest,H){
 let out=old;const edits=[];
 const one=(before,after,label)=>{const start=out.indexOf(before);if(start<0||out.indexOf(before,start+before.length)>=0)throw Error("Exact unique edit: "+label);edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);};
 const all=(before,after,label)=>{let pos=0;while(true){const start=out.indexOf(before,pos);if(start<0)break;edits.push({index:edits.length,label,start_utf16:start,before,after});out=out.slice(0,start)+after+out.slice(start+before.length);pos=start+after.length;}};
 all("finite196-native7","finite196-native8","Current run namespace and output paths");
 all("FINITE196_NATIVE7","FINITE196_NATIVE8","Current run schemas and exact control peer label");
 one('"""Copy116 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""','"""Copy118 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""',"Current admitted provider copy scope");
 one(old.match(/^MANIFEST_PIN=(.*)$/m)[0],"MANIFEST_PIN="+JSON.stringify(manifest.pin),"Frozen exact manifest identity");
 one(old.match(/^EXPECTED_COUNTS=(.*)$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(manifest.data.counts),"Exact selected source-derived counts");
 one("CURRENT_CONSUMED_COUNT=1017","CURRENT_CONSUMED_COUNT=1021","Latest exact exclusion count");
 one('len(latest_providers["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        latest_providers["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"]','len(latest_providers["providers"]) == 116 and\n        latest_providers["counts"]["total_object_bytes"] == 66441208',"Historical Native6 actual116 scope remains literal");
 one('latest["count"] == CURRENT_CONSUMED_COUNT and\n        latest["excluded_source_ids"] == latest_ids and\n        len(set(latest_ids)) == CURRENT_CONSUMED_COUNT,','latest["count"] == 1017 and\n        latest["excluded_source_ids"] == latest_ids and\n        len(set(latest_ids)) == 1017,',"Historical current1017 remains literal");
 const oldJoin='    require(latest["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1017"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1017 exclusion set")\n    providers = latest_providers["providers"]';
 one(oldJoin,manifest.authority_block,"Append actual Native7 mixed partition, exact118 and current1021");
 one("COPIED_ACTUAL116_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL118_EXISTING_SCOPE_NO_REEXECUTION","Current copied-provider origin label");
 let f=old;for(const e of edits){if(f.slice(e.start_utf16,e.start_utf16+e.before.length)!==e.before)throw Error("forward "+e.index);f=f.slice(0,e.start_utf16)+e.after+f.slice(e.start_utf16+e.before.length);}
 let r=out;for(const e of [...edits].reverse()){if(r.slice(e.start_utf16,e.start_utf16+e.after.length)!==e.after)throw Error("inverse "+e.index);r=r.slice(0,e.start_utf16)+e.before+r.slice(e.start_utf16+e.after.length);}
 if(f!==out||r!==old)throw Error("whole inverse");
 return{source:out,edits,before:H.textPin(old),after:H.textPin(out),before_utf8:old,after_utf8:out,forward_exact:true,inverse_exact:true};
}