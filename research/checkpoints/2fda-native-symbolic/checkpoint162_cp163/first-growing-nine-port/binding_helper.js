function ninePortBindings(sources, docs, copies, delta, closures, H) {
 const checks=[];const check=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const text=d=>d.complete_text||d.complete_declaration;
 const pin=d=>d.complete_pin||d.complete_declaration_pin;
 check("three-sources",sources.length===3,"Three current source modules.");
 check("eight-declarations",sources.reduce((n,s)=>n+s.declarations.length,0)===8,"Eight complete declarations.");
 check("four-exports",sources.reduce((n,s)=>n+s.ordered_public_endpoints.length,0)===4,"Four public endpoints.");
 for(const [i,s] of sources.entries()){
  check("source-"+i,same(H(s.complete_source),s.source),"Whole UTF8 current source identity.");
  check("imports-"+i,same([...s.complete_source.matchAll(/^import (.*)$/gm)].map(m=>m[1]),s.imports),"Literal direct import order.");
  check("prints-"+i,same([...s.complete_source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>s.namespace+"."+m[1]),s.ordered_public_endpoints),"Source ordered public prints.");
  check("audit-pin-"+i,same(H(s.literal_audit.complete_source),s.literal_audit.source),"Complete literal imported audit.");
  check("audit-options-"+i,["set_option Elab.async false","set_option pp.deepTerms true","set_option pp.maxSteps 1000000"].every(x=>s.literal_audit.complete_source.includes(x)),"Complete imported type printing guards.");
  check("audit-order-"+i,same([...s.literal_audit.complete_source.matchAll(/^#check (\S+)$/gm)].map(m=>m[1]),s.ordered_public_endpoints)&&same([...s.literal_audit.complete_source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),s.ordered_public_endpoints),"Literal assertions/checks/axioms order.");
  check("native-zero-"+i,s.native_status==="NEVER_STARTED","Current source has no native claim.");
  for(const [j,d] of s.declarations.entries()){
   check("decl-"+i+"-"+j,s.complete_source.includes(d.complete_text)&&same(H(d.complete_text),d.complete_pin),"Complete exact declaration.");
   check("header-"+i+"-"+j,same(H(d.header),d.header_pin)&&d.complete_text.startsWith(d.header),"Complete exact public/private header.");
   if(d.kind==="theorem"&&!d.private){
    const normalized=s.literal_audit.complete_source.replace(/\b_(h[A-Za-z0-9_']*|history)\b/g,"$1");
    check("literal-type-"+i+"-"+j,normalized.includes("example : "+d.full_type+" :="),"Literal full theorem type, alpha-renaming only unused proof binders.");
   }
  }
 }
 for(const [i,d] of docs.entries()){
  check("document-"+i,same(H(d.complete_source),d.source),"Complete defining document identity.");
  for(const [j,a] of d.selected_interfaces.entries()){
   check("api-text-"+i+"-"+j,d.complete_source.includes(text(a))&&same(H(text(a)),pin(a)),"Complete selected defining declaration.");
   if(a.header)check("api-header-"+i+"-"+j,text(a).startsWith(a.header)&&same(H(a.header),a.header_pin),"Complete exact selected header.");
  }
 }
 check("three-copies",copies.length===3&&copies.every(c=>c.exact_whole_declaration&&same(c.current_complete,c.donor_complete)&&c.credit===0),"Three whole accepted925d private copies, zero independent credit.");
 const restored=delta.complete_new_record.slice(0,-delta.appended_conjunct.length).replace(delta.replacements[0].after,delta.replacements[0].before).replace(delta.replacements[1].after,delta.replacements[1].before);
 check("record-forward",delta.complete_old_record.replace(delta.replacements[0].before,delta.replacements[0].after).replace(delta.replacements[1].before,delta.replacements[1].after)+delta.appended_conjunct===delta.complete_new_record,"Exact additive record construction.");
 check("record-reverse",restored===delta.complete_old_record,"Exact reverse record recovery; all prior witnesses/maps/four alternatives retained.");
 const word=sources[1].complete_source;
 check("accepted-tail-mapping",word.includes("A P N M 6 h.admissible_A h.admissible_P h.width_AP.symm")&&word.includes("(by omega) h.mode_A h.map_AP hA6")&&word.includes("using haLow7")&&word.includes("using haBack7"),"Exact SAME A-to-P call at start6 with source lower0/reverse1.");
 check("history-reverse-projection",sources[2].complete_source.includes("FirstGrowingActualEighthReducedHistory t L N M V v e a p c :=\n  history.1"),"Literal reverse projection to complete previous reduced history.");
 check("closure-scalar",closures[0].accepted.length===1&&closures[0].pending.length===1,"Scalar uses accepted PrefixInverse only.");
 check("closure-word",closures[1].accepted.length===3&&closures[1].pending.map(x=>x.module).includes("P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling"),"Word core retains exact prior pending coupling plus three accepted modules.");
 check("closure-history",closures[2].accepted.length===107&&closures[2].pending.length===9,"Exact current complete history import closure, including pending f5b28.");
 return {total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}