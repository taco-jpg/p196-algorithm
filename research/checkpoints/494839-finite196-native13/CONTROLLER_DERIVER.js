function deriveNative13Controller(old,manifestPin,authorityBlock,H){
 const edits=[];let s=old;
 function one(before,after,label){const at=s.indexOf(before);if(at<0||s.indexOf(before,at+before.length)>=0)throw Error("Nonunique controller edit: "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
 function all(before,after,label){let cursor=0,n=0;while(true){const at=s.indexOf(before,cursor);if(at<0)break;edits.push({label:label+" #"+(++n),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cursor=at+after.length;}if(!n)throw Error("Missing identity "+label);}
 all("native12","native13","current native identity");
 all("NATIVE12","NATIVE13","current schema identity");
 const oldPin=old.match(/^MANIFEST_PIN=(.+)$/m)[1];
 one("MANIFEST_PIN="+oldPin,"MANIFEST_PIN="+JSON.stringify(manifestPin),"exact frozen manifest pin");
 const counts={copied_providers:130,copied_object_bytes:72790536,new_sources:5,source_bytes:39866,drivers:5,driver_bytes:11296,public_types:24,ordered_audits:22};
 one(s.match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact complete target and provider counts");
 one("CURRENT_CONSUMED_COUNT=1033","CURRENT_CONSUMED_COUNT=1036","current consumption count");
 one('len(providers11["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers11["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"]',
     'len(providers11["providers"]) == 127 and\n        providers11["counts"]["total_object_bytes"] == 70841304',"preserve historical actual127 scope");
 one('current11["count"] == CURRENT_CONSUMED_COUNT and\n        current11["excluded_source_ids"] == ids11 and\n        len(set(ids11)) == CURRENT_CONSUMED_COUNT,',
     'current11["count"] == 1033 and\n        current11["excluded_source_ids"] == ids11 and\n        len(set(ids11)) == 1033,',"preserve historical current1033 scope");
 const begin=s.indexOf('    require(current11["excluded_source_ids"] == m["current_consumption"]');
 const end=s.indexOf('    available = {p["module"] for p in providers}',begin);
 if(begin<0||end<0)throw Error("Current authority boundary");
 one(s.slice(begin,end),authorityBlock+"\n","exact Native12 adoption plus separate held-type actual130 qualification");
 one("COPIED_ACTUAL127_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL130_EXISTING_SCOPE_NO_REEXECUTION","copied provider origin label");
 let f=old;for(const e of edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Controller forward mismatch");f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 let r=s;for(const e of [...edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Controller reverse mismatch");r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 if(f!==s||r!==old)throw Error("Controller whole inverse mismatch");
 return {schema:"P196_NATIVE13_COMPLETE_CONTROLLER_DERIVATION_V1",before:H.textPin(old),after:H.textPin(s),before_utf8:old,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true,expected_counts:counts};
}