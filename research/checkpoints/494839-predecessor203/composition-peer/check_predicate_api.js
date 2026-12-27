function checkFresh43Supplement(extra,refs,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const byPin=new Map([...refs,...extra.sources].map(s=>[s.pin.git_blob,s])),peq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 for(const s of extra.sources)ck("whole supplemental source "+s.module,peq(H.pin(s.text),s.pin));
 for(const r of extra.records){
  const pin=r.source??r.source_pin,s=byPin.get(pin.git_blob),start=r.start_byte??r.start_utf8,end=r.end_byte??r.end_utf8;
  ck("supplement source available "+r.name,!!s);
  ck("supplement source pin "+r.name,peq(s.pin,pin));
  ck("supplement full byte interval "+r.name,JSON.stringify(H.utf8(s.text).slice(start,end))===JSON.stringify(H.utf8(r.full)));
  ck("supplement reconstruction "+r.name,r.type+r.separator+r.body===r.full);
  for(const field of ["full","type","body"])ck("supplement "+field+" pin "+r.name,peq(H.pin(r[field]),r[field+"_pin"]));
 }
 return{schema:"p196-fresh43-predicate-api-supplement-comparison-v1",status:"PASS_SOURCE_IDENTITIES_ONLY",checks,count:checks.length,subject_changes:0,predicate_evaluations:0};
}
