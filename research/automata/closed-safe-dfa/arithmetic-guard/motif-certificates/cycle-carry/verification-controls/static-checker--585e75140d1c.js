function checkCycleCarryNative17(d,H){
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
  ok("own.import",eq(imports(d.source.raw),["P196.OriginalMotifCarryCoefficient"]));
  ok("driver.import",eq(imports(d.driver.raw),["P196.OriginalMotifCycleCarry"]));
  ok("own.declaration.count",d.declarations.declarations.length===11);
  ok("own.public.count",d.declarations.declarations.filter(r=>!r.private).length===5);
  ok("own.private.count",d.declarations.declarations.filter(r=>r.private).length===6);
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
  ok("types.count",d.full_types.types.length===5);
  ok("types.driver_complete",d.full_types.complete_driver_utf8===d.driver.raw);
  const aa=audits(d.source.raw),bb=audits(d.driver.raw);
  ok("audits.source_count",aa.length===3);ok("audits.driver_count",bb.length===3);
  ok("audits.exact_order",eq(aa,bb)&&eq(aa,d.full_types.ordered_axiom_audits));
  ok("audits.names_only",aa.every(x=>x.startsWith("P196.OriginalMotifCycleCarry.")));
  for(const t of d.full_types.types){
    const r=d.declarations.declarations.find(x=>x.qualified_name===t.qualified_name),label="type."+t.name;
    ok(label+".public",!!r&&!r.private);
    ok(label+".source_type",!!r&&t.complete_source_type===r.full_header);
    ok(label+".quantified_type",!!r&&norm(typeOf(r))===norm(t.complete_imported_type),r&&{expected:typeOf(r),observed:t.complete_imported_type});
    ok(label+".example_present",d.driver.raw.includes(t.complete_imported_example));
    ok(label+".whole_rhs",t.complete_imported_example.trim().endsWith(":=\n  "+t.qualified_name));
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
  ok("contracts.exact_counts",d.contracts.contracts.length===14&&d.contracts.whole_suppliers.length===6);
  ok("SDK.exact_counts",d.sdk.contracts.length===30&&d.sdk.whole_sources.length===8);
  const ps=JSON.parse(d.providers.raw),ctx=JSON.parse(d.context.raw),ad=JSON.parse(d.adoption.raw);
  pin("authority.providers",d.providers.raw,d.providers.pin);pin("authority.context",d.context.raw,d.context.pin);pin("authority.adoption",d.adoption.raw,d.adoption.pin);
  ok("authority143",ps.providers.length===143);ok("context1053",ctx.count===1053);
  ok("fresh_source_not_consumed",!ctx.excluded_source_ids.includes(d.source.pin.git_blob));
  const nodes=d.closure.nodes,seen=new Set(["Std"]);
  ok("closure.total17",nodes.length===17);ok("closure.qualified15",nodes.filter(x=>x.status==="EXACT_CURRENT143_QUALIFIED_PROVIDER").length===15);
  ok("closure.pending1",nodes.filter(x=>x.status==="CLOSED_SOURCE_AND_IMPORTED_TYPE_PEER_NATIVE_PENDING").length===1);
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
    ok("parent."+api.subject.module+".same_API",H.equal(sub.API,p.API.pin));
    ok("parent."+api.subject.module+".closed",review.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&Array.isArray(review.findings)&&review.findings.length===0);
  }
  for(const f of d.addition.files){
    pin("addition."+f.role+".before",f.before_utf8,f.before);pin("addition."+f.role+".after",f.after_utf8,f.after);
    ok("addition."+f.role+".empty_base",f.before_utf8==="");
    ok("addition."+f.role+".current_text",f.after_utf8===(f.role==="source"?d.source.raw:d.driver.raw));
  }
  for(const r of d.reuse.private_visibility_copies){
    ok("reuse."+r.name+".whole_literal",r.donor.full_declaration===r.own.full_declaration);
    ok("reuse."+r.name+".private_both",r.donor.private&&r.own.private);
  }
  ok("scope.correction_retained",d.source.raw.includes("99 * (T - 1) * weightedCarryTrace"));
  ok("scope.full_Frame_return",d.source.raw.includes("(hreturn : f p = f 0)"));
  ok("scope.full_edge",d.source.raw.includes("MotifEdge (f j) (f (j + 1))"));
  ok("scope.positive_probe_explicit",d.source.raw.includes("(hpositive : ∃ j, j < p ∧"));
  ok("scope.open_obligations",d.work.open_obligations.length===4);
  for(const r of d.measured_body.checks)ok("measured."+r.label,r.pass);
  pin("measured.diagnostic",d.diagnostic.raw,d.diagnostic.pin);
  const r=d.source_inverse.regions[0];
  ok("measured.one_region",d.source_inverse.regions.length===1);
  ok("measured.whole_forward",d.source_inverse.old_full_source_utf8.slice(0,r.start_utf16)+r.after_utf8+d.source_inverse.old_full_source_utf8.slice(r.start_utf16+r.before_utf8.length)===d.source.raw);
  ok("measured.whole_inverse",d.source.raw.slice(0,r.start_utf16)+r.before_utf8+d.source.raw.slice(r.start_utf16+r.after_utf8.length)===d.source_inverse.old_full_source_utf8);
  ok("measured.explicit_trace_type",r.after_utf8.includes("change 0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p at hp"));
  ok("measured.exact_zero_rewrite",r.after_utf8.includes("rw [hz] at hp"));
  ok("scope.no_execution",Object.values(d.work.execution).every(x=>x===0));
  return{schema:"P196_ORIGINAL_MOTIF_CYCLE_CARRY_NATIVE17_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PURE_STATIC_CHECKS_COMPLETE_NATIVE_PENDING",comparisons:checks.length,findings,checks,execution:"Pure string/identity/declaration/type/closure validation only; no Lean, kernel, helper, source, endpoint, or ref action."};
}
