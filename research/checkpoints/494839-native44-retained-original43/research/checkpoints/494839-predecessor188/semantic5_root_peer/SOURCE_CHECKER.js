function checkSemantic5(H,api,inv,texts,handoff) {
 const checks=[]; const c=(label,pass,details)=>checks.push({label,pass:!!pass,...(details?{details}: {})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const s of api.source_map)c("whole-source:"+s.module+":"+s.pin.git_blob,eq(H.pin(texts[s.pin.git_blob]),s.pin));
 for(const group of ["own","called","prior_public"])for(const d of (group==="prior_public"?api.prior_public.flatMap(x=>[x.before,x.after]):api[group])){
  const t=texts[d.source.git_blob],bytes=H.utf8(t),full=H.utf8(d.full);
  c(group+":"+d.qualified_name+":source-range",eq(bytes.slice(d.start_byte,d.end_byte),full));
  c(group+":"+d.qualified_name+":assembly",d.type+d.separator+d.body===d.full);
  for(const k of ["full","type","body"])c(group+":"+d.qualified_name+":"+k+"-pin",eq(H.pin(d[k]),d[k+"_pin"]));
  c(group+":"+d.qualified_name+":declaration",d.full.startsWith((d.private?"private ":"")+d.kind+" "+d.name));
 }
 for(const o of inv.operations){
  c("inverse:"+o.module+":after",texts[o.after.pin.git_blob]===o.after.text&&eq(H.pin(o.after.text),o.after.pin));
  c("inverse:"+o.module+":operation",o.before?o.operation==="replace_complete_source":o.operation==="create_complete_source");
  if(o.before)c("inverse:"+o.module+":before",texts[o.before.pin.git_blob]===o.before.text&&eq(H.pin(o.before.text),o.before.pin));
 }
 for(const p of inv.preserved_old_public){
  const b=api.prior_public.find(x=>x.qualified_name===p.name)?.before,a=api.own.find(x=>x.qualified_name===p.name);
  c("preserved:"+p.name+":complete",!!a&&!!b&&a.full===b.full);
  for(const k of ["full","type","body"])c("preserved:"+p.name+":"+k,!!a&&eq(a[k+"_pin"],p[k+"_pin"])&&eq(b[k+"_pin"],p[k+"_pin"]));
 }
 for(const s of handoff.current_sources){
  const t=texts[s.pin.git_blob],ns=t.match(/^namespace (\S+)$/m)[1];
  const ps=[...t.matchAll(/^#print axioms (\S+)$/gm)].map(x=>ns+"."+x[1]);
  c("prints:"+s.module,eq(ps,s.printed_declarations));
  c("holes:"+s.module,!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\s/m.test(t));
 }
 return {schema:"p196-root-semantic5-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAILED",checks,counts:{checks:checks.length,whole_sources:api.source_map.length,own:api.own.length,called:api.called.length,prior_public:api.prior_public.length},compiler_invocations:0,finite_evaluations:0};
}