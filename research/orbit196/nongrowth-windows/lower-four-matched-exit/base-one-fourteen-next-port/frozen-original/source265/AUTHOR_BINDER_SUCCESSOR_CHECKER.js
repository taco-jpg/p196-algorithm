function verifySource265PrivateBinderSuccessor(input) {
  const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
  const H=(0,eval)(input.hashCode+"\n({fingerprint})");
  const before=input.before,after=input.after,span=input.delta.spans[0];
  function blocks(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.indexOf("\n#check",m.index)).trimEnd()}));}
  const a=blocks(before),b=blocks(after),name="prior_fourteen_large_next_low",x=a.find(x=>x.name===name),y=b.find(x=>x.name===name);
  add("preimage.identity",H.fingerprint(before).git_blob_sha1===input.delta.preimage.git_blob_sha1,"Whole frozen df2d source.");
  add("current.identity",H.fingerprint(after).git_blob_sha1===input.delta.current.git_blob_sha1,"Whole current successor.");
  add("one.changed.span",input.delta.spans.length===1,"One private binder only.");
  add("before.occurrence",before.split(span.before).length===2,"Exactly one old contextual span.");
  add("after.occurrence",after.split(span.after).length===2,"Exactly one new contextual span.");
  add("whole.forward",before.replace(span.before,span.after)===after,"Complete forward reconstruction.");
  add("whole.inverse",after.replace(span.after,span.before)===before,"Complete preimage reconstruction.");
  add("all.declaration.names",a.length===49&&JSON.stringify(a.map(x=>x.name))===JSON.stringify(b.map(x=>x.name)),"All49 declaration names/order retained.");
  add("other48.whole.declarations",a.every((x,i)=>x.name===name||x.text===b[i].text),"Every other full declaration unchanged.");
  add("private.whole.alpha",x.text===y.text.replace("(_aBit : a≤1)","(aBit : a≤1)"),"Only private binder spelling differs.");
  add("private.proof.body",x.text.split(":= by")[1]===y.text.split(":= by")[1],"Entire proof body exact.");
  add("private.proposition.header",x.text.split(":= by")[0]===y.text.split(":= by")[0].replace("(_aBit : a≤1)","(aBit : a≤1)"),"Argument proposition, order and result exact.");
  for(const n of ["same_selected_one_fourteen_next_support","same_existing_lower_four_first_exit_one_fourteen_next_support"]){add("whole.public."+n,a.find(x=>x.name===n).text===b.find(x=>x.name===n).text,"Entire public declaration exact.");}
  add("full.audit.identity",H.fingerprint(input.audit).git_blob_sha1==="3aab0386821a06eeefe58751c49ae1a87df6c5ba","Whole full22/full22 audit unchanged.");
  add("imports.exact",JSON.stringify(before.match(/^import .+$/gm))===JSON.stringify(after.match(/^import .+$/gm)),"Both imports unchanged.");
  add("queries.exact",JSON.stringify(before.match(/^#(?:check|print axioms).+$/gm))===JSON.stringify(after.match(/^#(?:check|print axioms).+$/gm))&&after.match(/^#(?:check|print axioms).+$/gm).length===4&&input.audit.match(/^#(?:check|print axioms).+$/gm).length===4,"Exact4+4 command inventory.");
  add("private.safe.name",!/\baBit\b/.test(y.text)&&/\b_aBit\b/.test(y.text),"No unprefixed unused binder remains in this declaration.");
  add("state.definitions.exact",a.filter(x=>/^def /.test(x.text)).every(x=>x.text===b.find(y=>y.name===x.name).text),"All state predicates exact.");
  add("initial.freeze.preserved",before===input.firstComplete,"The initial complete freeze is preserved verbatim.");
  return {schema:"source265-private-binder-focused20-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows,initial115_rerun:false,proof_execution:false};
}
