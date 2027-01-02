function deriveNative30Controls(d,H){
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
 if(!H.equal(counts,d.expected_counts)||counts.copied_providers!==180||counts.copied_object_bytes!==94689880||counts.new_sources!==6||counts.drivers!==6||counts.source_bytes!==92593||counts.driver_bytes!==11401||counts.public_types!==14||counts.ordered_audits!==14)throw Error("Exact Root-adopted authority and fixed six-source counts required");
 if(typeof d.authority_block!=="string"||!d.authority_block.includes('adoption29 = json.loads(get_blob(m["baseline"]["native29_adoption"]))'))throw Error("Complete actual Native29 authority block required");
 const controller=make(d.controller,({one,all,get})=>{
  all("native29","native30","current native identity");all("NATIVE29","NATIVE30","current schema identity");
  one('"""Copy173 existing qualified Lean4.19 providers;','"""Copy180 existing qualified Lean4.19 providers;',"current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list driven complete counts");
  one("CURRENT_CONSUMED_COUNT=1099","CURRENT_CONSUMED_COUNT=1108","current exact consumption");
  one('current28["count"] == CURRENT_CONSUMED_COUNT and\n        current28["excluded_source_ids"] == ids28 and len(set(ids28)) == CURRENT_CONSUMED_COUNT,',
      'current28["count"] == 1099 and\n        current28["excluded_source_ids"] == ids28 and len(set(ids28)) == 1099,',"literal historical current1099");
  one('len(providers29["providers"]) == EXPECTED_COUNTS["copied_providers"]',
      'len(providers29["providers"]) == 173',"literal historical actual173 count");
  one('sum(row["object"]["bytes"] for row in providers29["providers"]) == EXPECTED_COUNTS["copied_object_bytes"]',
      'sum(row["object"]["bytes"] for row in providers29["providers"]) == 90506944',"literal historical actual173 object bytes");
  const begin=get().indexOf('    require(current28["excluded_source_ids"] == m["current_consumption"]'),end=get().indexOf('    available = {p["module"] for p in providers}',begin);
  if(begin<0||end<0)throw Error("Exact current authority insertion boundary");
  one(get().slice(begin,end),d.authority_block+"\n","Closed original Native29 actual admission and current180/current1108");
  one("COPIED_ACTUAL173_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL180_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE30_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native29","native30","fresh workflow identity");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact current controller bootstrap");
  one("Copy173 exact existing objects","Copy180 exact existing objects","current object-copy step label");
 },"P196_NATIVE30_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native29","Native30","new publisher entry");all("native29","native30","new activation state and paths");all("NATIVE29","NATIVE30","new activation schema");
 },"P196_NATIVE30_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}
