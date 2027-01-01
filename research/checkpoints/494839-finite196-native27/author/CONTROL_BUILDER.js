function deriveNative27Controls(d,H){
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
 if(!H.equal(counts,{copied_providers:168,copied_object_bytes:86736088,new_sources:5,source_bytes:112312,drivers:5,driver_bytes:10129,public_types:10,ordered_audits:10}))throw Error("Exact actual168 and fixed five-source counts");
 if(typeof d.authority_block!=="string"||!d.authority_block.includes('adoption26 = json.loads(get_blob(m["baseline"]["native26_adoption"]))'))throw Error("Complete actual Native26 authority block required");
 const controller=make(d.controller,({one,all,get})=>{
  all("native26","native27","current native identity");all("NATIVE26","NATIVE27","current schema identity");
  one('"""Copy164 existing qualified Lean4.19 providers;','"""Copy168 existing qualified Lean4.19 providers;',"current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1084","CURRENT_CONSUMED_COUNT=1089","current exact consumption");
  one('current24["count"] == CURRENT_CONSUMED_COUNT and\n        current24["excluded_source_ids"] == ids24 and\n        len(set(ids24)) == CURRENT_CONSUMED_COUNT,',
      'current24["count"] == 1084 and\n        current24["excluded_source_ids"] == ids24 and\n        len(set(ids24)) == 1084,',"literal historical current1084");
  one('len(providers25["providers"]) == EXPECTED_COUNTS["copied_providers"]',
      'len(providers25["providers"]) == 164',"literal historical actual164 count");
  one('sum(r["object"]["bytes"] for r in providers25["providers"]) ==\n            EXPECTED_COUNTS["copied_object_bytes"]',
      'sum(r["object"]["bytes"] for r in providers25["providers"]) == 84910496',"literal historical actual164 object bytes");
  const begin=get().indexOf('    require(current24["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","Closed original Native26 actual admission and current168/current1089");
  one("COPIED_ACTUAL164_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL168_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE27_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native26","native27","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy164 exact existing objects","Copy168 exact existing objects","current object-copy step label");
 },"P196_NATIVE27_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native26","Native27","new publisher entry");all("native26","native27","new activation state and paths");all("NATIVE26","NATIVE27","new activation schema");
 },"P196_NATIVE27_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}
