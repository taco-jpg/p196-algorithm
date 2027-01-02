function deriveNative23Controls(d,H){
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
 if(counts.copied_providers!==162||counts.copied_object_bytes!==84308200||counts.new_sources!==3||counts.new_sources!==d.manifest.data.build_order.length)throw Error("Exact actual162 and fixed three-source counts");
 if(typeof d.authority_block!=="string"||!d.authority_block.includes('adoption22 = json.loads(get_blob(m["baseline"]["native22_adoption"]))'))throw Error("Complete actual Native22 authority block required");
 const controller=make(d.controller,({one,all,get})=>{
  all("native22","native23","current native identity");all("NATIVE22","NATIVE23","current schema identity");
  one('"""Copy159 existing qualified Lean4.19 providers;','"""Copy162 existing qualified Lean4.19 providers;',"current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1075","CURRENT_CONSUMED_COUNT=1078","current exact consumption");
  one('current21["count"] == CURRENT_CONSUMED_COUNT and\n        current21["excluded_source_ids"] == ids21 and\n        len(set(ids21)) == CURRENT_CONSUMED_COUNT and',
      'current21["count"] == 1075 and\n        current21["excluded_source_ids"] == ids21 and\n        len(set(ids21)) == 1075 and',"literal historical current1075");
  one('len(providers22["providers"]) == EXPECTED_COUNTS["copied_providers"]',
      'len(providers22["providers"]) == 159',"literal historical actual159 count");
  one('sum(r["object"]["bytes"] for r in providers22["providers"]) ==\n            EXPECTED_COUNTS["copied_object_bytes"]',
      'sum(r["object"]["bytes"] for r in providers22["providers"]) == 83752408',"literal historical actual159 object bytes");
  const begin=get().indexOf('    require(current21["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","Closed original Native22 actual admission and current162/current1078");
  one("COPIED_ACTUAL159_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL162_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE23_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native22","native23","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy159 exact existing objects","Copy162 exact existing objects","current object-copy step label");
 },"P196_NATIVE23_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native22","Native23","new publisher entry");all("native22","native23","new activation state and paths");all("NATIVE22","NATIVE23","new activation schema");
 },"P196_NATIVE23_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}