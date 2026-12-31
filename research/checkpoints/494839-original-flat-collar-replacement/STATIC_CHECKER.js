function checkFlatPacket(subjects, closure, contracts, inverse, driverFix, H) {
  const comparisons = [];
  const check = (name, ok, details = null) => comparisons.push({name, pass:!!ok, ...(details === null ? {} : {details})});
  const eq = H.equal, pin = H.textPin;
  const norm = s => s.replace(/;/g, " ").replace(/\s+/g, " ").trim();
  const modules = new Map(closure.modules.map(m => [m.module,m]));
  check("two_own_modules", subjects.length === 2);
  check("own_declarations_31", subjects.reduce((n,s)=>n+s.declarations.length,0) === 31);
  check("public_types_23", subjects.reduce((n,s)=>n+s.public.length,0) === 23);
  check("ordered_audits_19", subjects.reduce((n,s)=>n+s.audits.length,0) === 19);
  for (const s of subjects) {
    check(s.module+".source_pin",eq(pin(s.source_text),s.source));
    check(s.module+".driver_pin",eq(pin(s.driver_text),s.driver));
    check(s.module+".source_namespace",s.source_text.includes("namespace "+s.module+"\n"));
    check(s.module+".driver_namespace",s.driver_text.includes("namespace "+s.module+".ImportedPublicTypes\n"));
    check(s.module+".driver_import",s.driver_text.startsWith("import "+s.module+"\n"));
    check(s.module+".noncomputable_driver",s.driver_text.includes("noncomputable section"));
    check(s.module+".autoImplicit_false",s.source_text.includes("set_option autoImplicit false"));
    check(s.module+".no_admission_or_native_eval",!/\b(sorry|admit|native_decide|unsafe)\b|#eval/.test(s.source_text));
    const audits=[...s.source_text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].startsWith(s.module+".")?m[1]:s.module+"."+m[1]);
    const driverAudits=[...s.driver_text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    check(s.module+".source_audit_order",eq(audits,s.audits));
    check(s.module+".driver_audit_order",eq(driverAudits,s.audits));
    const examples=[...s.driver_text.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)\s*(?=\n)/g)].map(m=>({full_type:m[1],target:m[2]}));
    check(s.module+".example_count",examples.length===s.public.length);
    s.public.forEach((d,i)=>{
      check(d.qualified_name+".driver_target",examples[i]?.target===d.qualified_name);
      check(d.qualified_name+".complete_driver_type",examples[i]&&norm(examples[i].full_type)===norm(d.full_type));
      check(d.qualified_name+".nonempty_type",d.full_type.length>0);
    });
    s.declarations.forEach(d=>{
      check(d.qualified_name+".literal_declaration",s.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
      check(d.qualified_name+".header_pin",eq(pin(d.full_header),d.header_identity));
      check(d.qualified_name+".declaration_pin",eq(pin(d.full_declaration),d.declaration_identity));
      check(d.qualified_name+".source_pin",eq(d.source,s.source));
    });
    const imports=[...s.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
    check(s.module+".exact_imports",eq(imports,s.imports));
    check(s.module+".closure_source",eq(modules.get(s.module)?.source,s.source));
  }
  check("whole_module_count_39",modules.size===39);
  const edges=[];
  for(const m of closure.modules){
    check(m.module+".whole_source_pin",eq(pin(m.source_text),m.source));
    const imports=[...m.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    check(m.module+".closure_imports",eq(imports,m.imports));
    for(const to of imports) {
      const kind=to.startsWith("P196.")?"project":"sdk";
      edges.push({from:m.module,to,kind});
      check(m.module+".dependency."+to,kind==="sdk"||modules.has(to));
    }
    if(!subjects.some(s=>s.module===m.module)){
      check(m.module+".actual_object_present",typeof m.object?.git_blob==="string"&&m.object.bytes>0&&typeof m.object.sha256==="string");
      check(m.module+".actual_authority_source",eq(m.current_authority.row.source,m.source));
      check(m.module+".actual_authority_object",eq(m.current_authority.row.object,m.object));
    }
  }
  check("exact_edge_multiset",eq(edges,closure.edges));
  check("project_edges_53",edges.filter(e=>e.kind==="project").length===53);
  check("sdk_edges_1",edges.filter(e=>e.kind==="sdk").length===1);
  const active=new Set(),done=new Set();
  const visit=n=>{if(active.has(n))return false;if(done.has(n))return true;active.add(n);for(const e of edges.filter(e=>e.from===n&&e.kind==="project"))if(!visit(e.to))return false;active.delete(n);done.add(n);return true;};
  check("acyclic_full_cone",subjects.every(s=>visit(s.module)));
  check("all_39_reachable",done.size===39);
  check("58_defining_contracts",contracts.length===58);
  check("unique_defining_contracts",new Set(contracts.map(d=>d.qualified_name)).size===contracts.length);
  for(const d of contracts){
    const m=modules.get(d.module);
    check(d.qualified_name+".provider_source",!!m&&eq(m.source,d.source));
    check(d.qualified_name+".provider_object",!!m&&eq(m.object,d.provider_object));
    check(d.qualified_name+".whole_decl_slice",!!m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check(d.qualified_name+".literal_header_hash",eq(pin(d.full_header),d.header_identity));
    check(d.qualified_name+".literal_body_hash",eq(pin(d.full_declaration),d.declaration_identity));
    check(d.qualified_name+".complete_type",d.full_type.length>0);
  }
  check("addition_inverse_only_two_new_files",inverse.additions.length===2&&inverse.additions.every(a=>a.before===null));
  inverse.additions.forEach((a,i)=>{
    check("addition."+i+".identity",eq(pin(a.after_source),a.after));
    check("addition."+i+".whole_current_source",subjects.some(s=>eq(s.source,a.after)&&s.source_text===a.after_source));
  });
  check("driver_layout_two_regions",driverFix.regions.length===2);
  check("driver_layout_before",eq(pin(driverFix.old_text),driverFix.before));
  check("driver_layout_after",eq(pin(driverFix.new_text),driverFix.after));
  let forward=driverFix.old_text;
  for(const r of [...driverFix.regions].reverse()){
    check("driver_layout.region."+r.source_start_utf16,forward.slice(r.source_start_utf16,r.source_start_utf16+r.before.length)===r.before);
    forward=forward.slice(0,r.source_start_utf16)+r.after+forward.slice(r.source_start_utf16+r.before.length);
  }
  check("driver_layout_forward",forward===driverFix.new_text);
  check("driver_layout_reverse",driverFix.new_text.split(driverFix.regions[0].after).join(driverFix.regions[0].before)===driverFix.old_text);
  check("driver_layout_only_separators",driverFix.new_text.replace(/;\n/g,"\n")===driverFix.old_text);
  check("source_history_preserved",subjects[1].source_text.includes("simp only [canonicalPredecessor, canonicalSource, if_neg hn0] <;> rfl"));
  check("positive_boundary_retained",subjects[0].source_text.includes("(hpositive : a = 9 → h = 8 → 0 < k)"));
  check("existing_zero_stock_exclusion",subjects[1].source_text.includes("RecordedHit 9 8 0 7")&&subjects[1].source_text.includes("exact source_rejected C hc hs hhit hw"));
  check("fixed_witness_record_retained",subjects[1].source_text.includes("OddEntryProvenance C v m z")&&subjects[1].source_text.includes("terminal_run := hrun"));
  check("distinct_P_C_retained",subjects[1].source_text.includes("(C : DFA N) (P : DFA K)")&&subjects[1].source_text.includes("P.accepts v ↔ H2 C v"));
  return {schema:"p196-flat-replacement-static-checks-v1",scope:"Static text, exact identity, type/driver, dependency graph and inverse comparisons only; no Lean/certificate/provider/source execution.",comparisons:comparisons.length,findings:comparisons.filter(x=>!x.pass),checks:comparisons};
}