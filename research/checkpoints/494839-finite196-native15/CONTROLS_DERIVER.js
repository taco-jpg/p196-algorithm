function deriveNative15Controls(d,H){
 const make=(old,mutate,schema)=>{let s=old;const edits=[];
  const one=(before,after,label)=>{const at=s.indexOf(before);if(at<0||s.indexOf(before,at+before.length)>=0)throw Error("Nonunique "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);};
  const all=(before,after,label)=>{let cur=0,n=0;for(;;){const at=s.indexOf(before,cur);if(at<0)break;edits.push({label:label+" #"+(++n),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cur=at+after.length;}if(!n)throw Error("Missing "+label);};
  mutate({one,all,get:()=>s});
  let fw=old;for(const e of edits){if(fw.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Forward body");fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}
  let rv=s;for(const e of [...edits].reverse()){if(rv.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Inverse body");rv=rv.slice(0,e.at_utf16)+e.before+rv.slice(e.at_utf16+e.after.length);}
  if(fw!==s||rv!==old)throw Error("Whole exact text inverse");
  return{source:s,inverse:{schema,before:H.textPin(old),after:H.textPin(s),before_utf8:old,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true}};
 };
 if(!d.manifest||!/^[0-9a-f]{40}$/.test(d.manifest.pin.git_blob))throw Error("Frozen final manifest required");
 const counts=d.manifest.data.counts;
 if(counts.copied_providers!==138||counts.copied_object_bytes!==76907488||counts.new_sources!==d.manifest.data.build_order.length)throw Error("Exact current138 and selected-source counts");
 const controller=make(d.controller,({one,all,get})=>{
  all("native14","native15","current native identity");
  all("NATIVE14","NATIVE15","current schema identity");
  one('"""Copy135 existing qualified Lean4.19 providers;', '"""Copy138 existing qualified Lean4.19 providers;', "current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1041","CURRENT_CONSUMED_COUNT=1044","current exact consumption");
  one('current13["count"] == CURRENT_CONSUMED_COUNT and\n        current13["excluded_source_ids"] == ids13 and\n        len(set(ids13)) == CURRENT_CONSUMED_COUNT,',
      'current13["count"] == 1041 and\n        current13["excluded_source_ids"] == ids13 and\n        len(set(ids13)) == 1041,',"literal historical current1041");
  one('len(providers14["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers14["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and\n        sum(r["object"]["bytes"] for r in providers14["providers"]) == EXPECTED_COUNTS["copied_object_bytes"]',
      'len(providers14["providers"]) == 135 and\n        providers14["counts"]["total_object_bytes"] == 75146040 and\n        sum(r["object"]["bytes"] for r in providers14["providers"]) == 75146040',"literal historical actual135");
  const begin=get().indexOf('    require(current13["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","closed original Native14 admission and current138/current1044");
  one("COPIED_ACTUAL135_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL138_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
  one('        require(peer["status"] == target["peer_status"] and',
      '        require(target["peer_identity_layout"] in ("SUBJECT", "TOP_LEVEL"), "Exact peer identity layout")\n' +
      '        peer_identity = peer if target["peer_identity_layout"] == "TOP_LEVEL" else peer["subject"]\n' +
      '        require(peer["status"] == target["peer_status"] and', "Explicit closed source-peer identity representation");
  one('            peer["subject"]["source"] == target["source"] and\n' +
      '            peer["subject"]["driver"] == target["public_type_audit"]["source"] and\n' +
      '            peer["subject"]["API"] == target["api"], "Independent exact source/type peer")',
      '            peer_identity["source"] == target["source"] and\n' +
      '            peer_identity["driver"] == target["public_type_audit"]["source"] and\n' +
      '            peer_identity["API"] == target["api"], "Independent exact source/type peer")',
      "Exact source/driver/API pin equality under the frozen peer representation");
 },"P196_NATIVE15_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native14","native15","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy135 exact existing objects","Copy138 exact existing objects","current object-copy step label");
 },"P196_NATIVE15_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native14","Native15","new publisher entry");
  all("native14","native15","new activation state and paths");
  all("NATIVE14","NATIVE15","new activation schema");
 },"P196_NATIVE15_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}