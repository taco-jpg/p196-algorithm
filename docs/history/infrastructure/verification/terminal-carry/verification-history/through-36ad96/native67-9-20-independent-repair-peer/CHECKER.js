function checkRepairInputs(inputs,H){
 const checks=[];const check=(name,ok,detail)=>checks.push({name,pass:!!ok,detail});
 function declarations(raw){
  const rx=/^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure)\s+([A-Za-z0-9_'.]+)/gm,ms=[...raw.matchAll(rx)];
  return ms.map((m,i)=>{let block=raw.slice(m.index,i+1<ms.length?ms[i+1].index:raw.length).replace(/\n#print axioms[\s\S]*$/,"").trimEnd();while(block.endsWith("-/")){const at=block.lastIndexOf("/-");if(at<0)break;block=block.slice(0,at).trimEnd();}const cut=(m[2]==="theorem"||m[2]==="lemma")?block.indexOf(":= by"):m[2]==="structure"?-1:block.indexOf(":=");return{name:m[3],visibility:m[1]||"public",kind:m[2],full_block:block,header:(cut<0?block:block.slice(0,cut)).trimEnd()};});
 }
 for(const t of inputs.subjects){
  const p="index"+t.index,old=t.before.full_source,now=t.after.full_source,d=t.inverse.document;
  check(p+".old_pin",H.equal(H.textPin(old),d.before));check(p+".new_pin",H.equal(H.textPin(now),d.after));
  let f=old;const positions=[];
  for(const[i,c]of d.changes.entries()){const at=c.offset_utf16===undefined?f.indexOf(c.old):c.offset_utf16;check(p+".region"+i+".before",at>=0&&f.slice(at,at+c.old.length)===c.old);positions.push(at);f=f.slice(0,at)+c.new+f.slice(at+c.old.length);}
  check(p+".whole_forward",f===now);
  for(let i=d.changes.length-1;i>=0;i--){const c=d.changes[i],at=positions[i];check(p+".region"+i+".after",f.slice(at,at+c.new.length)===c.new);f=f.slice(0,at)+c.old+f.slice(at+c.new.length);}
  check(p+".whole_reverse",f===old);
  for(const[tag,re]of[["imports",/^import .*$/gm],["options",/^set_option .*$/gm],["audits",/^#print axioms .*$/gm]])check(p+"."+tag,H.equal(old.match(re)||[],now.match(re)||[]));
  const od=declarations(old),nd=declarations(now);check(p+".no_removed_declarations",od.every(x=>nd.some(y=>y.name===x.name&&y.kind===x.kind)));
  for(const x of od){const y=nd.find(z=>z.name===x.name&&z.kind===x.kind);check(p+".header."+x.name,x.header===y?.header);}
  for(const x of od.filter(x=>!t.modified_existing_names.includes(x.name))){const y=nd.find(z=>z.name===x.name&&z.kind===x.kind);check(p+".other_body."+x.name,x.full_block===y?.full_block);}
  const added=nd.filter(n=>!od.some(o=>o.name===n.name));check(p+".new_helpers_exact",H.equal(added.map(x=>x.name),t.new_private_helpers));check(p+".new_helpers_private",added.every(x=>x.visibility==="private"));
  check(p+".receipt_source",H.equal(t.original_receipt.document.source,d.before));check(p+".receipt_rejected",t.original_receipt.document.status==="REJECTED"&&t.original_receipt.document.original_invocations===1&&t.original_receipt.document.accepted_provider_invocations===0&&!t.original_receipt.document.adoptable_object);
  check(p+".limits_preserved",t.original_receipt.document.limits.timeout_seconds===1200&&t.original_receipt.document.limits.jobs===1&&t.original_receipt.document.limits.address_space_bytes===6442450944);
  for(const ch of["stdout","stderr"]){const pin=H.textPin(t[ch].raw),expected=t.original_receipt.document[ch];check(p+"."+ch+".bytes",pin.bytes===expected.bytes);check(p+"."+ch+".sha256",pin.sha256===expected.sha256);}
  const result=inputs.batch.results.find(x=>x.module===t.module);check(p+".batch_receipt",result&&H.equal(result.source,d.before)&&result.status==="REJECTED"&&result.exit_code===1);
  check(p+".same_module_selection",inputs.selection.subjects[t.index].module===t.module&&H.equal(inputs.selection.subjects[t.index].source,d.before));
  check(p+".fresh_not_old_consumed",!inputs.old_ledger.consumed_source_ids.includes(d.after.git_blob));check(p+".fresh_not_original67_invoked",!inputs.batch.results.some(x=>x.source.git_blob===d.after.git_blob));
  check(p+".no_placeholder_or_axiom",!/\b(sorry|admit|native_decide)\b/.test(now)&&!/^axiom\s/m.test(now));
 }
 return{schema:"P196_NATIVE67_9_20_INDEPENDENT_STATIC_CHECKS_V1",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{lean:0,source:0,certificate:0,provider:0,controller:0,native:0}};
}
