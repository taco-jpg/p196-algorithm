function deriveNative35Controls(d,H){
 const make=(old,mutate,schema)=>{let s=old;const edits=[];
  const one=(before,after,label)=>{const at=s.indexOf(before);if(at<0||s.indexOf(before,at+before.length)>=0)throw Error("Nonunique "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);};
  const all=(before,after,label)=>{let cur=0,n=0;for(;;){const at=s.indexOf(before,cur);if(at<0)break;if(/^(?:native|NATIVE|Native)\d+$/.test(before)&&/\d/.test(s[at+before.length]||"")){cur=at+before.length;continue;}edits.push({label:label+" #"+(++n),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cur=at+after.length;}if(!n)throw Error("Missing "+label);};
  mutate({one,all,get:()=>s});
  let fw=old;for(const e of edits){if(fw.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Forward body");fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}
  let rv=s;for(const e of [...edits].reverse()){if(rv.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Inverse body");rv=rv.slice(0,e.at_utf16)+e.before+rv.slice(e.at_utf16+e.after.length);}
  if(fw!==s||rv!==old)throw Error("Whole exact text inverse");
  return{source:s,inverse:{schema,before:H.textPin(old),after:H.textPin(s),before_utf8:old,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true}};
 };
 if(!d.manifest||!/^[0-9a-f]{40}$/.test(d.manifest.pin.git_blob))throw Error("Frozen final manifest required");
 const counts=d.manifest.data.counts;
 if(!H.equal(counts,d.expected_counts)||counts.copied_providers!==195||counts.copied_object_bytes!==105690600||counts.new_sources!==9||counts.drivers!==9||counts.source_bytes!==173535||counts.driver_bytes!==17402||counts.public_types!==28||counts.ordered_audits!==28)throw Error("Exact adopted195 and fixed nine-source counts required");
 const block=typeof d.authority_block==="string"?d.authority_block:d.authority_block.raw;
 if(!block.includes('adoption34 = json.loads(get_blob(m["baseline"]["native34_adoption"]))')||!block.includes('{"prior192":providers33["binary_full_readback"],"native34":adoption34["binary_full_readback"]}'))throw Error("Complete exact actual34 authority block required");
 const controller=make(d.controller,({one,all,get})=>{
  all("native34","native35","fresh native route excluding subsequent digits");all("NATIVE34","NATIVE35","fresh schema route excluding subsequent digits");
  one('"""Copy192 existing qualified Lean4.19 providers;','"""Copy195 existing qualified Lean4.19 providers;',"current descriptive provider count");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"exact final manifest");
  one(get().match(/^EXPECTED_COUNTS=.+$/m)[0],"EXPECTED_COUNTS="+JSON.stringify(counts),"exact source-list counts");
  one("CURRENT_CONSUMED_COUNT=1125","CURRENT_CONSUMED_COUNT=1130","actual current1130");
  one('current32["count"] == CURRENT_CONSUMED_COUNT and\n        current32["excluded_source_ids"] == ids32 and len(set(ids32)) == CURRENT_CONSUMED_COUNT and',
      'current32["count"] == 1125 and\n        current32["excluded_source_ids"] == ids32 and len(set(ids32)) == 1125 and',"historical complete current1125");
  one('len(providers33["providers"]) == EXPECTED_COUNTS["copied_providers"]','len(providers33["providers"]) == 192',"historical actual192 count");
  one('sum(row["object"]["bytes"] for row in providers33["providers"]) == EXPECTED_COUNTS["copied_object_bytes"]','sum(row["object"]["bytes"] for row in providers33["providers"]) == 103566304',"historical actual192 object bytes");
  one('    adoption32 = json.loads(get_blob(m["baseline"]["native32_adoption"]))','    prior_manifest34 = json.loads(get_blob(m["baseline"]["native34_original_manifest"]))\n    adoption32 = json.loads(get_blob(m["baseline"]["native32_adoption"]))',"bind historical32 and zero33 assertions to original34 manifest");
  one('    require(current32["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1125"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,',
      '    require(current32["excluded_source_ids"] == prior_manifest34["current_consumption"]["excluded_source_ids"] and\n        prior_manifest34["current_consumption"]["authority"] == m["baseline"]["current1125"] and\n        prior_manifest34["current_consumption"]["count"] == 1125,',"retain historical current1125 against exact original34 ledger");
  const a=get().indexOf('    zero33 = '),b=get().indexOf('    available = {p["module"] for p in providers}',a);
  if(a<0||b<0)throw Error("Exact zero33 historical block");
  const z=get().slice(a,b);
  const zz=z.replace('"object_bytes":EXPECTED_COUNTS["copied_object_bytes"]','"object_bytes":103566304').replace('"provider_count":EXPECTED_COUNTS["copied_providers"],"source_identity_count":CURRENT_CONSUMED_COUNT','"provider_count":192,"source_identity_count":1125')
   .replaceAll('m["build_order"]','prior_manifest34["build_order"]').replaceAll('m["public_type_audits_by_module"]','prior_manifest34["public_type_audits_by_module"]').replaceAll('m["counts"]','prior_manifest34["counts"]');
  if(zz===z)throw Error("Historical zero33 exact original34 context required");
  one(z,zz,"preserve zero33 complete history and original five-source context");
  one('    available = {p["module"] for p in providers}',block+'\n    available = {p["module"] for p in providers}',"append actual195/current1130 authority after all retained history");
  one("COPIED_ACTUAL192_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL195_EXISTING_SCOPE_NO_REEXECUTION","current copied provider label");
 },"P196_NATIVE35_WHOLE_CONTROLLER_INVERSE_V1");
 const runtimeLines=s=>s.split("\n").filter(line=>line.includes('OUT.parent/("native'));
 const rt=runtimeLines(controller.source);if(rt.length!==2||!H.equal(rt,runtimeLines(d.controller))||rt.some(line=>!line.includes("native311-runtime-")))throw Error("Literal numeric native311 runtime path");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native34","native35","fresh workflow route");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact controller bootstrap");
  one("Copy192 exact existing objects","Copy195 exact existing objects","current exact provider count");
 },"P196_NATIVE35_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native34","Native35","fresh publisher function");all("native34","native35","fresh activation paths and state");all("NATIVE34","NATIVE35","fresh activation schema");
 },"P196_NATIVE35_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,scope:"Fresh identity, actual195/current1130 authority, and explicit historical original34 context only. No source/type/runtime/object/axiom or partial-partition gate is weakened.",native_invocations:0,activation_invocations:0,ref_actions:0};
}
