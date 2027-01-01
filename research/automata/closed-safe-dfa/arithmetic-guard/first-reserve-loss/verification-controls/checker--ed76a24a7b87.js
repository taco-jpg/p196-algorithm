function checkFirstReserveLossRepairPair(data,H) {
  const failures=[]; let comparisons=0;
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const ok=(label,value)=>{comparisons++;if(!value)failures.push(label);};
  const pin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const audits=(raw,ns)=>raw.split("\n").filter(s=>s.startsWith("#print axioms ")).map(s=>s.slice(14).trim()).map(n=>n.includes(".")?n:ns+"."+n);
  ok("original34 exact accepted/rejected/uninvoked partition",data.adoption.source_and_type_admissions.length===4&&data.adoption.rejected_sources.length===1&&data.adoption.uninvoked.length===14);
  ok("original34 complete observer comparisons",data.adoption.comparisons===2614&&Array.isArray(data.adoption.findings)&&data.adoption.findings.length===0);
  ok("current960 cardinality",data.context.count===960&&data.context.excluded_source_ids.length===960&&new Set(data.context.excluded_source_ids).size===960);
  ok("current58 provider count",data.qualified.providers.length===58&&data.qualified.counts.providers===58);
  ok("current58 byte sum",data.qualified.providers.reduce((s,r)=>s+r.object.bytes,0)===38653904&&data.qualified.counts.object_bytes===38653904);
  ok("failed stdout binding",pin(H.textPin(data.stdout),data.adoption.rejected_sources[0].evidence.source_stdout));
  ok("old failed source is consumed",data.context.excluded_source_ids.includes(data.roles[0].old.subject.source.git_blob));
  ok("preventive old source has not entered",!data.context.excluded_source_ids.includes(data.roles[1].old.subject.source.git_blob));
  for(const d of data.roles){
    const pre=d.role+":";
    ok(pre+"new complete source identity",pin(H.textPin(d.source),d.sourcePin));
    ok(pre+"unchanged driver identity",pin(H.textPin(d.driver),d.old.subject.driver));
    ok(pre+"whole original driver literal",d.driver===d.old.complete_public_type_driver.whole_utf8);
    ok(pre+"inverse original source identity",pin(H.textPin(d.inverse.before_utf8),d.old.subject.source));
    ok(pre+"inverse revised source",d.inverse.after_utf8===d.source&&pin(d.inverse.after,d.sourcePin));
    let forward=d.inverse.before_utf8;
    for(const [i,r]of d.inverse.regions.entries()){ok(pre+"forward region "+i,forward.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
    ok(pre+"complete forward inverse",forward===d.source);
    let reverse=d.source;
    for(const [i,r]of [...d.inverse.regions].reverse().entries()){ok(pre+"reverse region "+i,reverse.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
    ok(pre+"complete reverse inverse",reverse===d.inverse.before_utf8);
    ok(pre+"expected exact region count",d.inverse.regions.length===(d.role==="original"?6:4));
    ok(pre+"all declaration count",d.declarations.length===d.old.own_declarations.length);
    for(const [i,c]of d.declarations.entries()){
      const old=d.old.own_declarations[i];
      ok(pre+c.name+" whole current span",d.source.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      ok(pre+c.name+" header span",d.source.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.full_header);
      ok(pre+c.name+" original whole header",c.full_header===old.full_header);
      ok(pre+c.name+" current source identity",pin(c.source,d.sourcePin));
      ok(pre+c.name+" declaration digest",pin(H.textPin(c.full_declaration),c.declaration_identity));
      ok(pre+c.name+" correct changed body classification",c.body_changed===(c.full_declaration!==old.full_declaration));
      ok(pre+c.name+" only declared changed body",c.body_changed===d.changed.includes(c.name));
    }
    ok(pre+"public type count",d.types.length===d.old.public_types.length);
    for(const[i,t]of d.types.entries()){
      const old=d.old.public_types[i];
      ok(pre+t.name+" full type retained",t.full_type===old.full_type&&t.full_header===old.full_header);
      ok(pre+t.name+" complete imported example retained",t.full_imported_example===old.full_imported_example);
      ok(pre+t.name+" full current driver span",d.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
      ok(pre+t.name+" current source/type binding",pin(t.source,d.sourcePin)&&pin(t.driver,d.old.subject.driver));
    }
    ok(pre+"source ordered audits",stable(audits(d.source,d.old.subject.namespace))===stable(d.auditNames));
    ok(pre+"driver ordered audits",stable(audits(d.driver,d.old.subject.namespace))===stable(d.auditNames));
    ok(pre+"unsupported contradiction removed",!/\bby_contra\b/.test(d.source));
    ok(pre+"explicit constructor addition fact",d.source.includes("(Int.ofNat_add (actualStock q L c n 0 i).toNat 1)"));
    ok(pre+"explicit constructor nonnegativity fact",d.source.includes("exact Int.ofNat_nonneg _"));
    ok(pre+"fresh source eligibility",!data.context.excluded_source_ids.includes(d.sourcePin.git_blob));
    const by=new Map(d.closure.modules.map(r=>[r.module,r])),order=d.closure.topological_order;
    ok(pre+"exact topological node order",stable(order)===stable(d.closure.modules.map(r=>r.module))&&new Set(order).size===order.length);
    for(const r of d.closure.modules){
      for(const m of r.imports.filter(m=>m!=="Std"))ok(pre+r.module+" dependency "+m,by.has(m)&&order.indexOf(m)<order.indexOf(r.module));
      const q=data.qualified.providers.find(p=>p.module===r.module);
      if(q)ok(pre+r.module+" exact existing provider",pin(r.source,q.source)&&pin(r.object,q.object)&&stable(r.imports)===stable(q.imports));
      else ok(pre+r.module+" source only",!r.object);
    }
    ok(pre+"cone qualified count",d.closure.modules.filter(r=>r.object).length===d.closure.counts.qualified_providers);
    ok(pre+"cone own binding",pin(by.get(d.old.subject.module).source,d.sourcePin));
    ok(pre+"defining contract count",d.contracts.length===d.old.direct_defining_contracts.contracts.length);
    for(const[i,c]of d.contracts.entries()){
      const raw=data.suppliers[c.source.git_blob];
      ok(pre+c.qualified_name+" whole source available",typeof raw==="string"&&pin(H.textPin(raw),c.source));
      ok(pre+c.qualified_name+" exact definition span",typeof raw==="string"&&raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      ok(pre+c.qualified_name+" complete header retained",c.full_header===d.old.direct_defining_contracts.contracts[i].full_header);
      ok(pre+c.qualified_name+" current graph owner",pin(c.source,by.get(c.module).source));
    }
  }
  for(const c of data.std.contracts){
    const raw=data.suppliers[c.source.git_blob];
    ok(c.qualified_name+" official source exact",typeof raw==="string"&&pin(H.textPin(raw),c.source));
    ok(c.qualified_name+" exact declaration extent",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  }
  return {schema:"P196_FIRST_RESERVE_LOSS_REPAIR_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS",comparisons,findings:failures.length,failures,scope:"Text, byte, inverse, header/type, original custody and current dependency joins only. No Lean/compiler/type/provider execution."};
}
