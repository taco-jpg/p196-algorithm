function checkZeroTransport(d,H){
  const checks=[], findings=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ok=(label,value,detail=null)=>{checks.push({label,pass:!!value});if(!value)findings.push({label,detail});};
  const pin=(label,raw,p)=>ok(label,H.equal(H.textPin(raw),p));
  const norm=s=>s.replace(/\s+/g,"").replace(/,\)/g,")");
  const audits=s=>s.split("\n").filter(x=>/^#print axioms /.test(x)).map(x=>x.slice(14).trim());
  const imports=s=>s.split("\n").filter(x=>/^import /.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
  const typeOf=r=>{
    const s=r.full_header.replace(/^(?:private\s+)?(?:def|theorem|abbrev)\s+\S+\s*/,"");
    let depth=0,cut=-1;
    for(let i=0;i<s.length;i++){const c=s[i];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0){cut=i;break;}}
    if(cut<0)throw Error("complete header colon "+r.name);
    const args=s.slice(0,cut).trim(),result=s.slice(cut+1).trim();
    return args ? "∀ "+args+", "+result : result;
  };
  pin("own.source",d.source.raw,d.source.pin);pin("own.driver",d.driver.raw,d.driver.pin);
  ok("own.import",eq(imports(d.source.raw),["P196.OriginalMotifCarryCoefficient","P196.OriginalMotifZeroDefectCommutation","P196.OriginalMotifCentralCarryProbe"]));
  ok("driver.import",eq(imports(d.driver.raw),["P196.OriginalMotifZeroDefectTransport"]));
  ok("own.declaration.count",d.declarations.declarations.length===3);
  ok("own.public.count",d.declarations.declarations.filter(r=>!r.private).length===3);
  ok("own.private.count",d.declarations.declarations.filter(r=>r.private).length===0);
  ok("own.structure.count",d.declarations.declarations.filter(r=>r.kind==="structure").length===0);
  ok("own.no_sorry_or_admit",!/\b(sorry|admit)\b/.test(d.source.raw));
  ok("own.no_native_or_eval_command",!/#(?:eval|reduce)|\bnative_decide\b/.test(d.source.raw));
  ok("own.no_imported_private_numeric",!d.source.raw.includes("value_nextColumns"));
  for(const r of d.declarations.declarations){
    const label="own."+r.name;
    ok(label+".whole_slice",d.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ok(label+".header_prefix",r.full_declaration.startsWith(r.full_header));
    pin(label+".header_identity",r.full_header,r.header_identity);pin(label+".declaration_identity",r.full_declaration,r.declaration_identity);
    ok(label+".start_byte",H.textPin(d.source.raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
    ok(label+".end_byte",H.textPin(d.source.raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
    ok(label+".owner",H.equal(r.source,d.source.pin));
  }
  ok("types.count",d.full_types.types.length===3);
  ok("types.driver_complete",d.full_types.complete_driver_utf8===d.driver.raw);
  const aa=audits(d.source.raw),bb=audits(d.driver.raw);
  ok("audits.source_count",aa.length===3);ok("audits.driver_count",bb.length===3);
  ok("audits.exact_order",eq(aa,bb)&&eq(aa,d.full_types.ordered_axiom_audits));
  ok("audits.names_only",aa.every(x=>x.startsWith("P196.OriginalMotifZeroDefectTransport.")));
  for(const t of d.full_types.types){
    const r=d.declarations.declarations.find(x=>x.qualified_name===t.qualified_name),label="type."+t.name;
    ok(label+".public",!!r&&!r.private);
    ok(label+".source_type",!!r&&t.complete_source_type===r.full_header);
    ok(label+".quantified_type",!!r&&norm(typeOf(r))===norm(t.complete_imported_type),r&&{expected:typeOf(r),observed:t.complete_imported_type});
    ok(label+".example_present",d.driver.raw.includes(t.complete_imported_example));
    ok(label+".whole_rhs",t.driver_RHS===t.qualified_name+" "+["e hz","e hne hz","p f e hne hz"][t.index]&&t.complete_imported_example.trim().endsWith(t.driver_RHS));
    pin(label+".type_identity",t.complete_imported_type,t.type_identity);
    pin(label+".example_identity",t.complete_imported_example,t.example_identity);
    ok(label+".audit",t.axiom_audit===null||aa.includes(t.axiom_audit));
  }
  for(const [kind,packet,wholes] of [["project",d.contracts,d.contracts.whole_suppliers],["SDK",d.sdk,d.sdk.whole_sources]]){
    for(const w of wholes)pin(kind+".whole."+w.module,w.full_source_utf8,w.source);
    for(const r of packet.contracts){
      const w=wholes.find(x=>x.module===r.module),label=kind+"."+r.qualified_name;
      ok(label+".source_owner",!!w&&H.equal(w.source,r.source));
      ok(label+".complete_slice",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
      ok(label+".header_prefix",r.full_declaration.startsWith(r.full_header));
      pin(label+".header_identity",r.full_header,r.header_identity);pin(label+".declaration_identity",r.full_declaration,r.declaration_identity);
      ok(label+".start_byte",!!w&&H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
      ok(label+".end_byte",!!w&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
      if(kind==="project")ok(label+".public",r.private===false&&r.visibility==="public");
    }
  }
  ok("contracts.exact_counts",d.contracts.contracts.length===19&&d.contracts.whole_suppliers.length===9);
  ok("SDK.exact_counts",d.sdk.contracts.length===22&&d.sdk.whole_sources.length===7);
  const ps=JSON.parse(d.providers.raw),ctx=JSON.parse(d.context.raw),ad=JSON.parse(d.adoption.raw);
  pin("authority.providers",d.providers.raw,d.providers.pin);pin("authority.context",d.context.raw,d.context.pin);pin("authority.adoption",d.adoption.raw,d.adoption.pin);
  ok("authority143",ps.providers.length===143);ok("context1053",ctx.count===1053);
  ok("fresh_source_not_consumed",!ctx.excluded_source_ids.includes(d.source.pin.git_blob));
  const nodes=d.closure.nodes,seen=new Set(["Std"]);
  ok("closure.total19",nodes.length===19);ok("closure.qualified15",nodes.filter(x=>x.status==="EXACT_CURRENT143_QUALIFIED_PROVIDER").length===15);
  ok("closure.pending3",nodes.filter(x=>x.status==="CLOSED_SOURCE_AND_IMPORTED_TYPE_PEER_NATIVE_PENDING").length===3);
  ok("closure.own1",nodes.filter(x=>x.status==="OWN_SOURCE_UNCOMPILED").length===1);
  for(const n of nodes){
    const w=d.closure_sources.find(x=>x.module===n.module),label="closure."+n.module;
    ok(label+".whole_source",!!w&&H.equal(w.source,n.source));
    pin(label+".source_hash",w.full_source_utf8,n.source);
    ok(label+".literal_imports",eq(imports(w.full_source_utf8),n.imports));
    ok(label+".topology",n.imports.every(x=>!x.startsWith("P196.")||seen.has(x)));
    if(n.status==="EXACT_CURRENT143_QUALIFIED_PROVIDER"){
      const i=n.qualification.path[1],r=ps.providers[i];
      ok(label+".valid_locator",n.qualification.path[0]==="providers"&&Number.isInteger(i)&&i>=0&&!!r);
      ok(label+".current_authority",H.equal(n.qualification.document,d.providers.pin));
      ok(label+".exact_source",r&&r.module===n.module&&H.equal(r.source,n.source));
      ok(label+".exact_object",r&&H.equal(r.object,n.object));
      ok(label+".exact_imports",r&&eq(r.imports,n.imports));
    }else ok(label+".no_object_credit",n.object===null);
    seen.add(n.module);
  }
  for(const p of d.parents){
    const api=JSON.parse(p.API.raw),review=JSON.parse(p.peer.raw),sub=review.subject||review;
    pin("parent."+api.subject.module+".API",p.API.raw,p.API.pin);
    pin("parent."+api.subject.module+".peer",p.peer.raw,p.peer.pin);
    ok("parent."+api.subject.module+".same_source",H.equal(api.subject.source,p.source.pin)&&H.equal(sub.source,p.source.pin));
    ok("parent."+api.subject.module+".same_API",H.equal(sub.API||sub.api,p.API.pin));
    ok("parent."+api.subject.module+".closed",["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(review.status)&&Array.isArray(review.findings)&&review.findings.length===0);
  }
  for(const f of d.addition.files){
    pin("addition."+f.role+".before",f.before_utf8,f.before);pin("addition."+f.role+".after",f.after_utf8,f.after);
    ok("addition."+f.role+".empty_base",f.before_utf8==="");
    ok("addition."+f.role+".current_text",f.after_utf8===(f.role==="source"?d.source.raw:d.driver.raw));
  }
  const body=JSON.parse(d.body_review.raw);
  pin("prior_body_review",d.body_review.raw,d.body_review.pin);
  ok("prior_body.current_source",H.equal(body.subject.source,d.source.pin));
  ok("prior_body.current_driver",H.equal(body.subject.driver,d.driver.pin));
  ok("prior_body.inverse_exact",body.checks.filter(x=>x.label.startsWith("exact_")).every(x=>x.pass));
  ok("prior_body.zero_findings",body.mathematical_findings.length===0&&body.checks.every(x=>x.pass));
  for(const t of d.full_types.types){
    const r=d.declarations.declarations.find(x=>x.qualified_name===t.qualified_name);
    const eh=t.complete_imported_example.slice(0,t.complete_imported_example.indexOf(":=")).replace(/^example\s*/,"");
    const sh=r.full_header.replace(/^theorem\s+\S+\s*/,"");
    ok("example."+t.name+".full_binders_conclusion",norm(eh)===norm(sh));
  }
  ok("authority.old140_literal",eq(ps.providers.slice(0,140),JSON.parse(d.historical_providers.raw).providers));
  ok("authority.exact_admissions",ad.source_and_type_admissions.length===3);
  for(const x of d.contracts.contracts){
    const n=nodes.find(n=>n.module===x.module);
    ok("contract_owner."+x.qualified_name+".current_source",!!n&&H.equal(x.source,n.source));
    if(n.status==="EXACT_CURRENT143_QUALIFIED_PROVIDER")ok("contract_owner."+x.qualified_name+".locator",eq(x.qualification,n.qualification));
    else ok("contract_owner."+x.qualified_name+".API_peer",H.equal(x.qualification.API,n.API)&&H.equal(x.qualification.peer,n.peer));
  }
  ok("scope.full_edge",d.source.raw.includes("MotifEdge (f j) (f (j + 1))"));
  ok("scope.nonempty_transport",d.declarations.declarations[1].full_header.includes("(hne : a.motif ≠ [])"));
  ok("scope.probe_no_nonempty",!d.declarations.declarations[0].full_header.includes("hne"));
  ok("scope.same_local_probe",d.declarations.declarations[2].full_header.includes("(reflectedCarryValue (f j))"));
  ok("scope.exact_cast_bridge",d.source.raw.includes("Int.ofNat_mul, Int.ofNat_eq_coe, Int.natCast_pow"));
  ok("scope.no_execution",Object.values(d.work.execution).every(x=>x===0));
  return{schema:"P196_ORIGINAL_MOTIF_ZERO_DEFECT_TRANSPORT_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PURE_STATIC_CHECKS_COMPLETE_NATIVE_PENDING",comparisons:checks.length,findings,checks,execution:"Pure string/identity/declaration/type/closure validation only; no Lean, kernel, helper, source, endpoint, or ref action."};
}