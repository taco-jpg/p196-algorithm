function checkCorrection(H,old,current,history,context){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const from="VERIFIED_ACTUAL_ENTERED_SOURCE_UNION_ONLY",to="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION";
 ck("status actual context",context.status===to);
 ck("one old literal",old.controller.split(from).length===2);
 ck("one current literal",current.controller.split(to).length===2);
 ck("only controller literal changed",old.controller.replace(from,to)===current.controller);
 ck("whole controller reverse",current.controller.replace(to,from)===old.controller);
 const a=JSON.stringify(H.textPin(old.controller)),b=JSON.stringify(H.textPin(current.controller));
 ck("only workflow pin changed",old.workflow.replace(a,b)===current.workflow);
 ck("whole workflow reverse",current.workflow.replace(b,a)===old.workflow);
 for(const doc of history.documents){ck(doc.subject+" before identity",eq(H.textPin(doc.before_utf8),doc.before));ck(doc.subject+" after identity",eq(H.textPin(doc.after_utf8),doc.after));let s=doc.before_utf8;for(const r of doc.regions){ck(doc.subject+" region before",s.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);s=s.slice(0,r.start_utf16)+r.after+s.slice(r.start_utf16+r.before.length);}ck(doc.subject+" whole forward",s===doc.after_utf8);for(const r of [...doc.regions].reverse()){ck(doc.subject+" region after",s.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);s=s.slice(0,r.start_utf16)+r.before+s.slice(r.start_utf16+r.after.length);}ck(doc.subject+" whole reverse",s===doc.before_utf8);}
 ck("counts unchanged",eq(old.interface.counts,current.interface.counts));
 ck("source order unchanged",eq(old.interface.source_order,current.interface.source_order));
 ck("five freeze fields unchanged",eq(old.interface.root_freeze,current.interface.root_freeze));
 ck("held history explicit",current.interface.preentry_correction.prior_freeze_status==="HELD_SUPERSEDED_NEVER_STAGED_OR_ACTIVATED");
 return{schema:"P196_GUARD33_BOUNDED_STATUS_SUCCESSOR_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}