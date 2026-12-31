function check(x,H) {
  const rows=[]; const ck=(label,ok)=>rows.push({label,ok:!!ok});
  ck("whole source identity",H.equal(H.textPin(x.source),x.declarations.source));
  ck("whole driver identity",H.equal(H.textPin(x.driver),x.declarations.driver));
  ck("14 whole own declarations",x.declarations.own_declarations.length===14);
  ck("6 full imported examples",x.declarations.public_types.length===6);
  for(const d of x.declarations.own_declarations) {
    ck(d.name+" exact whole source interval",x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    ck(d.name+" exact header interval",x.source.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length)===d.full_header);
    ck(d.name+" header hash",H.equal(H.textPin(d.full_header),d.header_identity));
    ck(d.name+" declaration hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  }
  for(const r of x.declarations.public_types) {
    const d=x.declarations.own_declarations.find(d=>d.qualified_name===r.name);
    ck(r.name+" public source row",!!d&&!d.private);
    ck(r.name+" full header",r.full_header===d.full_header);
    ck(r.name+" full quantified type",r.full_type===d.full_type);
    ck(r.name+" exact driver interval",x.driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
    ck(r.name+" complete example",r.full_imported_example===d.full_header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example")+" :=\n  @"+d.qualified_name+" "+d.args.join(" "));
    ck(r.name+" example hash",H.equal(H.textPin(r.full_imported_example),r.example_identity));
  }
  ck("source ordered six audits",H.equal([...x.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),x.declarations.source_audits));
  ck("driver ordered six audits",H.equal([...x.driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),x.declarations.qualified_audits));
  for(const c of x.declarations.private_copies) {
    const d=x.declarations.own_declarations.find(d=>d.name===c.name);
    ck(c.name+" literal current private body",d&&d.private&&d.full_declaration===c.text);
    ck(c.name+" exact original copied text",x.copySources[c.source].includes(c.text));
    ck(c.name+" original whole source identity",H.textPin(x.copySources[c.source]).git_blob===c.source);
  }
  for(const c of x.contracts.contracts) {
    const r=x.closure.modules.find(r=>r.module===c.module);
    ck(c.qualified_name+" owner source exact",r&&H.equal(r.source,c.source));
    ck(c.qualified_name+" complete header hash",H.equal(H.textPin(c.full_header),c.header_identity));
    ck(c.qualified_name+" complete declaration hash",H.equal(H.textPin(c.full_declaration),c.declaration_identity));
    if(x.ownerTexts[c.module]) {
      ck(c.qualified_name+" owner full text hash",H.equal(H.textPin(x.ownerTexts[c.module]),c.source));
      ck(c.qualified_name+" exact defining interval",x.ownerTexts[c.module].slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    }
  }
  ck("52 unique project modules",x.closure.modules.length===52&&new Set(x.closure.modules.map(r=>r.module)).size===52);
  ck("complete dependency order",x.closure.topological_order.length===52&&new Set(x.closure.topological_order).size===52);
  for(const e of x.closure.project_edges)ck(e.from+" imports "+e.to,x.closure.topological_order.indexOf(e.to)>=0&&x.closure.topological_order.indexOf(e.to)<x.closure.topological_order.indexOf(e.from));
  for(const r of x.closure.modules)for(const d of r.imports||[])if(d.startsWith("P196."))ck(r.module+" dependency covered "+d,x.closure.project_edges.some(e=>e.from===r.module&&e.to===d));
  for(const r of x.priorClosure.modules)if(r.module!=="P196.CarrySwitchRunPairing")ck(r.module+" inherited row unchanged",H.equal(r,x.closure.modules.find(n=>n.module===r.module)));
  ck("current55 source metadata exact",H.equal(x.closure.modules.find(r=>r.module==="P196.CarrySwitchRunPairing").source,x.currentPairingSource));
  ck("no admitted proof placeholders",!/(\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b)/m.test(x.source));
  ck("no existential window replacement",!x.source.includes("original_common_window_stock_phases"));
  ck("existing cycle prefix formula reused",x.source.includes("rw [cycle_prefix_formula c p hReturn s k i]"));
  ck("explicit all-coordinate sign hypothesis",x.source.includes("(hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)"));
  const failed=rows.filter(r=>!r.ok);
  return {schema:"P196_ORIGINAL_NONDEPLETING_TAIL_STATIC_CHECKS_V1",status:failed.length?"FINDINGS":"PASS_STATIC_SOURCE_ONLY",comparisons:rows.length,failures:failed,checks:rows,execution:{Lean:0,source:0,driver:0,provider:0,archive:0,endpoint:0,ref:0}};
}
