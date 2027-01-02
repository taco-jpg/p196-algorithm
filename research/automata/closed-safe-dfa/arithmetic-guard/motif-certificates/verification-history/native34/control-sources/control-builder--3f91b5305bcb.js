function deriveNative34Controls(d,H){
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
 if(!H.equal(counts,d.expected_counts)||counts.copied_providers!==192||counts.copied_object_bytes!==103566304||counts.new_sources!==5||counts.drivers!==5||counts.source_bytes!==74469||counts.driver_bytes!==9305||counts.public_types!==14||counts.ordered_audits!==14)throw Error("Exact unchanged authority and same five-source counts required");
 if(typeof d.zero_entry_block!=="string"||!d.zero_entry_block.includes('zero33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_closure"]))'))throw Error("Complete closed Native33 zero-entry block required");
 const controller=make(d.controller,({one,all,get})=>{
  one('{"prior185":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]}',
      '{"prior189":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]}',
      "Measured one-key outer prior189 custody correction; nested historical prior185 remains literal");
  all("native33","native34","Fresh native routing identity excluding numeric continuations");
  all("NATIVE33","NATIVE34","Fresh output schema identity excluding numeric continuations");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),"Exact frozen same-five manifest");
  const anchor='    available = {p["module"] for p in providers}';
  one(anchor,d.zero_entry_block+"\n"+anchor,"Separate complete Native33 zero-entry history before literal fresh intake gates");
 },"P196_NATIVE34_WHOLE_CONTROLLER_INVERSE_V1");
 const runtimeLines=src=>src.split("\n").filter(line=>line.includes('OUT.parent/("native'));
 const rt=runtimeLines(controller.source);if(rt.length!==2||!H.equal(rt,runtimeLines(d.controller))||rt.some(line=>!line.includes("native311-runtime-")))throw Error("Literal executable numeric native311 runtime paths required");
 const cp=H.textPin(controller.source);
 const workflow=make(d.workflow,({one,all,get})=>{
  all("native33","native34","Fresh workflow routing identity excluding numeric continuations");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"Exact new controller bootstrap");
 },"P196_NATIVE34_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.publisher,({all})=>{
  all("Native33","Native34","New publisher declaration");
  all("native33","native34","New activation state and paths");
  all("NATIVE33","NATIVE34","New activation schema");
 },"P196_NATIVE34_WHOLE_PUBLISHER_INVERSE_V1");
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<a.length;i++)out[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return out;};
 const before=defs(d.controller),after=defs(controller.source);
 const functions=Object.keys(before).map(name=>({name,literal:before[name]===after[name],before:H.textPin(before[name]),after:H.textPin(after[name])}));
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])if(before[name]!==after[name])throw Error("Inherited native gate changed: "+name);
 return{controller,workflow,publisher,functions,expected_counts:counts,native_invocations:0,activation_invocations:0,ref_actions:0};
}
