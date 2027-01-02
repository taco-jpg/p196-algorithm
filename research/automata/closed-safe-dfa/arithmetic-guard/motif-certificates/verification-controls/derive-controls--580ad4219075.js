function deriveNative17Controls(d,H){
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
 if(counts.copied_providers!==143||counts.copied_object_bytes!==79250792||counts.new_sources!==d.manifest.data.build_order.length)throw Error("Exact current143 and selected-source counts");
 const controller=make(d.controller,({one,all,get})=>{
  all("native16","native17","current native identity");
  all("NATIVE16","NATIVE17","current schema identity");
  one('"""Copy140 existing qualified Lean4.19 providers;', '"""Copy143 existing qualified Lean4.19 providers;', "current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1048","CURRENT_CONSUMED_COUNT=1053","current exact consumption");
  one('current15["count"] == CURRENT_CONSUMED_COUNT and\n        current15["excluded_source_ids"] == ids15 and\n        len(set(ids15)) == CURRENT_CONSUMED_COUNT,',
      'current15["count"] == 1048 and\n        current15["excluded_source_ids"] == ids15 and\n        len(set(ids15)) == 1048,',"literal historical current1048");
  one('len(providers16["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers16["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and\n        sum(r["object"]["bytes"] for r in providers16["providers"]) == EXPECTED_COUNTS["copied_object_bytes"]',
      'len(providers16["providers"]) == 140 and\n        providers16["counts"]["total_object_bytes"] == 77433688 and\n        sum(r["object"]["bytes"] for r in providers16["providers"]) == 77433688',"literal historical actual140");
  const begin=get().indexOf('    require(current15["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","closed original Native16 admission and current143/current1053");
  one("COPIED_ACTUAL140_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL143_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE17_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native16","native17","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy140 exact existing objects","Copy143 exact existing objects","current object-copy step label");
 },"P196_NATIVE17_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native16","Native17","new publisher entry");
  all("native16","native17","new activation state and paths");
  all("NATIVE16","NATIVE17","new activation schema");
 },"P196_NATIVE17_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}