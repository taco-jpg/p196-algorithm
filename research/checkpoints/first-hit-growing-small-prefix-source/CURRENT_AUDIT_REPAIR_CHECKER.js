function reviewGrowingAuditNamespace(input, fingerprint) {
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const d=JSON.parse(input.delta.text),cur=input.audit.text,old=input.old_audit.text;
 const prior=JSON.parse(input.prior_peer.text);
 for(const key of ["source","audit","old_audit","delta","foundation","prior_peer"])
   add("pin."+key,same(fingerprint(input[key].text),input[key].pin),input[key].pin);
 add("prior.source",same(prior.source,input.source.pin),prior.source);
 add("prior.literal",same(prior.full_audit,input.old_audit.pin),prior.full_audit);
 add("delta.source",same(d.unchanged_source,input.source.pin),true);
 add("delta.current",same(d.after_audit,input.audit.pin),true);
 add("unique.before",old.split(d.edit.before).length-1===1,1);
 add("unique.after",cur.split(d.edit.after).length-1===1,1);
 add("whole.forward",old.replace(d.edit.before,d.edit.after)===cur,true);
 add("whole.inverse",cur.replace(d.edit.after,d.edit.before)===old,true);
 add("only.namespace_line",d.edit.after===d.edit.before+"open OverflowCarryNormalization\n"&&input.audit.pin.bytes-input.old_audit.pin.bytes===32,32);
 const suffix=s=>s.slice(s.indexOf("\ntheorem "));
 add("whole.literal_suffix",suffix(old)===suffix(cur),true);
 const lines=(s,r)=>s.split("\n").filter(x=>r.test(x));
 add("imports.unchanged",same(lines(old,/^import /),lines(cur,/^import /)),lines(cur,/^import /));
 add("options.unchanged",same(lines(old,/^set_option /),lines(cur,/^set_option /)),true);
 add("queries.unchanged",same(lines(old,/^#(?:check|print)\b/),lines(cur,/^#(?:check|print)\b/)),true);
 add("literal_inventory",same([...cur.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),prior.interfaces.map(x=>x.name+"_literal")),true);
 add("literal_arities.retained",same(prior.interfaces.map(x=>x.source_and_literal_inputs),[9,7,0]),[9,7,0]);
 add("six_outputs",lines(cur,/^#(?:check|print)\b/).length===6,6);
 add("iterPairs.uses",(cur.match(/\biterPairs\b/g)||[]).length===120,120);
 const f=input.foundation.text,at=f.indexOf("def iterPairs ");
 add("iterPairs.actual_namespace",at>=0&&f.slice(f.lastIndexOf("namespace ",at),at).startsWith("namespace OverflowCarryNormalization\n"),true);
 return {pass:rows.every(x=>x.pass),comparison_count:rows.length,checks:rows};
}
