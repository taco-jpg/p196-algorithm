function deriveNative18Controls(d,H){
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
 if(counts.copied_providers!==145||counts.copied_object_bytes!==79883880||counts.new_sources!==d.manifest.data.build_order.length)throw Error("Exact current145 and selected-source counts");
 const controller=make(d.controller,({one,all,get})=>{
  all("native17","native18","current native identity");
  all("NATIVE17","NATIVE18","current schema identity");
  one('"""Copy143 existing qualified Lean4.19 providers;', '"""Copy145 existing qualified Lean4.19 providers;', "current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1053","CURRENT_CONSUMED_COUNT=1058","current exact consumption");
  one('current16["count"] == CURRENT_CONSUMED_COUNT and\n        current16["excluded_source_ids"] == ids16 and\n        len(set(ids16)) == CURRENT_CONSUMED_COUNT,',
      'current16["count"] == 1053 and\n        current16["excluded_source_ids"] == ids16 and\n        len(set(ids16)) == 1053,',"literal historical current1053");
  one('len(providers17["providers"]) == EXPECTED_COUNTS["copied_providers"] and\n        providers17["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and\n        sum(r["object"]["bytes"] for r in providers17["providers"]) == EXPECTED_COUNTS["copied_object_bytes"]',
      'len(providers17["providers"]) == 143 and\n        providers17["counts"]["total_object_bytes"] == 79250792 and\n        sum(r["object"]["bytes"] for r in providers17["providers"]) == 79250792',"literal historical actual143");
  const begin=get().indexOf('    require(current16["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","closed original Native17 admission and current145/current1058");
  one("COPIED_ACTUAL143_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL145_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE18_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native17","native18","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy143 exact existing objects","Copy145 exact existing objects","current object-copy step label");
 },"P196_NATIVE18_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native17","Native18","new publisher entry");
  all("native17","native18","new activation state and paths");
  all("NATIVE17","NATIVE18","new activation schema");
 },"P196_NATIVE18_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}