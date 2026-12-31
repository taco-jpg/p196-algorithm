function reviewCanonicalProvenance(input,H) {
  const {api,closure,source,driver,cache}=input;
  const checks=[];
  function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function pinEq(a,b){return !!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);}
  function codeOnly(s){
    let out="",i=0,nesting=0,str=false;
    while(i<s.length){
      const a=s[i],b=s[i+1];
      if(nesting){if(a==="/"&&b==="-"){nesting++;i+=2;}else if(a==="-"&&b==="/"){nesting--;i+=2;}else i++;out+=" ";continue;}
      if(str){if(a==="\\"){i+=2;out+="  ";continue;}if(a==='"')str=false;i++;out+=" ";continue;}
      if(a==="/"&&b==="-"){nesting=1;i+=2;out+="  ";continue;}
      if(a==="-"&&b==="-"){while(i<s.length&&s[i]!=="\n")i++;out+="\n";continue;}
      if(a==='"'){str=true;i++;out+=" ";continue;}
      out+=a;i++;
    }
    return out;
  }
  const mods=new Map(closure.modules.map(m=>[m.module,m]));
  check("unique whole modules",mods.size===closure.modules.length);
  check("37 whole modules",mods.size===37);
  check("source literal identity",pinEq(H.textPin(source),api.subjects[0].source));
  check("source text equals subject",source===api.subjects[0].source_text);
  check("driver literal identity",pinEq(H.textPin(driver),api.public_type_drivers[0].source));
  check("driver text equals subject driver",driver===api.public_type_drivers[0].source_text);
  const edges=[];
  for(const m of closure.modules){
    check("whole source pin "+m.module,pinEq(H.textPin(m.source_text),m.source));
    const imps=[...codeOnly(m.source_text).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
    check("whole imports "+m.module,JSON.stringify(imps)===JSON.stringify(m.imports));
    check("no unchecked proof token "+m.module,!/\b(sorry|admit|axiom|native_decide)\b/.test(codeOnly(m.source_text)));
    for(const p of imps.filter(x=>x.startsWith("P196."))){check("closed edge "+m.module+" -> "+p,mods.has(p));edges.push({consumer:m.module,provider:p});}
  }
  const edgeKeys=xs=>xs.map(x=>x.consumer+" -> "+x.provider).sort();
  check("derived graph equals API",JSON.stringify(edgeKeys(edges))===JSON.stringify(edgeKeys(api.graph)));
  check("derived graph equals closure",JSON.stringify(edgeKeys(edges))===JSON.stringify(edgeKeys(closure.graph)));
  const native=[...cache.restored_rows,...cache.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
  for(const p of api.current_provider_catalogue){
    const q=native.find(x=>x.module===p.module);
    check("actual parent source "+p.module,pinEq(p.source,q?.source));
    check("actual parent object "+p.module,pinEq(p.object,q?.object));
    check("whole parent source "+p.module,pinEq(p.source,mods.get(p.module)?.source));
  }
  check("32 actual parents",api.current_provider_catalogue.length===32);
  check("4 pending parents explicit",api.current_pending_prerequisites.length===4);
  for(const p of api.current_pending_prerequisites)check("pending parent exact "+p.module,pinEq(p.source,mods.get(p.module)?.source));
  for(const d of [...api.direct_defining_contracts,...api.own_declarations]){
    const m=mods.get(d.module),label=d.qualified_name;
    check("contract source "+label,pinEq(d.source,m?.source));
    check("whole declaration slice "+label,m?.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("whole declaration pin "+label,pinEq(H.textPin(d.full_declaration),d.declaration_identity));
    check("complete header pin "+label,pinEq(H.textPin(d.full_header),d.header_identity));
    check("complete header is prefix "+label,d.full_declaration.startsWith(d.full_header));
  }
  check("38 defining contracts",api.direct_defining_contracts.length===38);
  check("9 own declarations",api.own_declarations.length===9);
  const pubs=api.own_declarations.filter(x=>x.visibility==="public");
  check("6 public and 3 private",pubs.length===6&&api.own_declarations.length-pubs.length===3);
  const typeRows=api.public_type_drivers[0].public_types;
  for(const d of pubs){
    const t=typeRows.find(x=>x.qualified_name===d.qualified_name);
    check("exact driver type "+d.name,t?.full_header===d.full_header&&t?.full_type===d.full_type);
    check("full declaration has proof "+d.name,d.full_declaration.includes(":= by"));
    const asExample=d.full_header.replace(/^theorem\s+\w+/,"example");
    check("complete header in actual driver "+d.name,driver.includes(asExample+" :="));
  }
  const auditNames=pubs.map(x=>x.qualified_name);
  check("API audit ordering",JSON.stringify(api.ordered_audits)===JSON.stringify(auditNames));
  check("driver audit ordering",JSON.stringify(api.public_type_drivers[0].ordered_audits)===JSON.stringify(auditNames));
  const rawAudits=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>"P196.OriginalArithmeticGuard.CanonicalEntryProvenance."+x[1]);
  check("actual source audit order",JSON.stringify(rawAudits(source))===JSON.stringify(auditNames));
  check("actual driver audit order",JSON.stringify(rawAudits(driver))===JSON.stringify(auditNames));
  check("fixed-point complete let type",pubs.find(x=>x.name==="canonical_replacement_fixed").return_type.includes("let z := canonicalPredecessor")&&driver.includes("let z := canonicalPredecessor"));
  check("own module only imports saturation",JSON.stringify(mods.get(api.subjects[0].module).imports)===JSON.stringify(["P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant"]));
  return {schema:"P196_ROOT494839_CANONICAL_PROVENANCE_PEER_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_replay:0};
}
