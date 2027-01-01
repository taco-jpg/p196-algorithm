export default function repairBodyCheck(X,H){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>H.canonical(a)===H.canonical(b);
 const pin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const decls=s=>{const ms=[...s.matchAll(/^(?:private )?theorem\s+(\w+)/gm)];return ms.map((m,i)=>({name:m[1],start:m.index,end:i+1<ms.length?ms[i+1].index:s.indexOf("\n#print axioms",m.index)>=0?s.indexOf("\n#print axioms",m.index):s.length,header:s.slice(m.index,s.indexOf(" := by",m.index))}));};
 for(const x of X.subjects){
  const p=x.name,d=x.inverse;
  check(p+" before identity",pin(H.textPin(x.before),d.before)&&x.before===d.whole_before_utf8);
  check(p+" after identity",pin(H.textPin(x.after),d.after)&&x.after===d.whole_after_utf8);
  check(p+" exactly one measured replacement",d.regions.length===1);
  const r=d.regions[0],s=r.start_utf16;
  check(p+" exact before extent",x.before.slice(s,s+r.before.length)===r.before);
  check(p+" whole forward reconstruction",x.before.slice(0,s)+r.after+x.before.slice(s+r.before.length)===x.after);
  check(p+" exact after extent",x.after.slice(s,s+r.after.length)===r.after);
  check(p+" whole reverse reconstruction",x.after.slice(0,s)+r.before+x.after.slice(s+r.after.length)===x.before);
  check(p+" unchanged prefix and suffix",x.before.slice(0,s)===x.after.slice(0,s)&&x.before.slice(s+r.before.length)===x.after.slice(s+r.after.length));
  check(p+" exact byte increase",H.textPin(x.after).bytes-H.textPin(x.before).bytes===x.byte_delta);
  const bd=decls(x.before),ad=decls(x.after);
  check(p+" unchanged complete declaration order",same(bd.map(z=>z.name),ad.map(z=>z.name))&&ad.length===x.declaration_count);
  for(let i=0;i<bd.length;i++){
   const b=bd[i],a=ad[i];
   check(p+" unchanged header "+a.name,b.header===a.header);
   if(a.name!==x.changed_declaration)check(p+" unchanged other declaration "+a.name,x.before.slice(b.start,b.end)===x.after.slice(a.start,a.end));
   else check(p+" only targeted body contains replacement",b.start<s&&s+r.before.length<=b.end&&a.start<s&&s+r.after.length<=a.end);
  }
  check(p+" driver equals reviewed selected32 driver",x.driver===x.reviewed_driver&&pin(H.textPin(x.driver),x.driver_pin));
  const audit=t=>[...t.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  check(p+" ordered source audits literal",same(audit(x.before),audit(x.after))&&audit(x.after).length===x.audit_count);
  check(p+" exact qualified driver audit order",same(audit(x.driver),x.audit_names));
  check(p+" complete imported example count",[...x.driver.matchAll(/^example\b/gm)].length===x.type_count);
  check(p+" measured diagnostic identity",pin(H.textPin(x.stdout),d.measured_original32_stdout));
  check(p+" original normalization diagnostics retained",x.stdout.includes("0 + p * 1")&&x.stdout.includes("Int.ofNat")&&x.stdout.includes("omega could not prove")&&x.stdout.includes("sorryAx"));
  check(p+" concrete actualStock change before rewrites",r.after.indexOf("change actualStock")<r.after.indexOf("rw [Nat.mul_one,Nat.zero_add,Int.one_mul] at hOnce"));
  check(p+" rewrites before unfolding",r.after.indexOf("rw [Nat.mul_one,Nat.zero_add,Int.one_mul] at hOnce")<r.after.indexOf("unfold actualStock at hOnce"));
  check(p+" canonical local integer casts",!r.after.includes("Int.ofNat")&&(r.after.match(/: Int\)/g)||[]).length===3);
  check(p+" original return and zero iteration retained",r.after.includes("simpa only [hReturn,iterate,Nat.add_zero] using hOnce"));
  check(p+" final original omega consumer remains",x.after.slice(s+r.after.length,s+r.after.length+100).includes("omega"));
 }
 return {schema:"P196_ORIGINAL32_POSITIVE_TAIL_MEASURED_REPAIR_BODY_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
