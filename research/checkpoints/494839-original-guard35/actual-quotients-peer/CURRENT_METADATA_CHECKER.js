function reviewQuotientRebind(H,inv,reads){
 const checks=[],eq=(label,a,b)=>checks.push({label,ok:H.equal(a,b)}),serialize=x=>JSON.stringify(x,null,2)+"\n";
 for(const d of inv.documents){const r=reads.find(x=>x.name===d.document),p=JSON.parse(r.before.raw),base=JSON.parse(r.before.raw);
  eq(d.document+" before pin",H.textPin(r.before.raw),d.before);eq(d.document+" after pin",H.textPin(r.after.raw),d.after);
  for(const o of d.operations){eq(d.document+" before presence "+o.field,Object.hasOwn(p,o.field),o.before_present);if(o.before_present)eq(d.document+" before field "+o.field,p[o.field],o.before);if(o.after_present)p[o.field]=o.after;else delete p[o.field];}
  eq(d.document+" whole forward bytes",serialize(p),r.after.raw);
  for(const o of [...d.operations].reverse()){eq(d.document+" after presence "+o.field,Object.hasOwn(p,o.field),o.after_present);if(o.after_present)eq(d.document+" after field "+o.field,p[o.field],o.after);if(o.before_present)p[o.field]=o.before;else delete p[o.field];}
  eq(d.document+" whole inverse bytes",serialize(p),r.before.raw);eq(d.document+" restored structure",p,base);
 }
 return {schema:"P196_ROOT_ACTUAL_QUOTIENT_REBIND_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:0};
}