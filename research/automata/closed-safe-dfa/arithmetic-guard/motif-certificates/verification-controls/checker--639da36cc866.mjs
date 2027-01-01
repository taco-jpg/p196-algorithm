export function checkMotifFour(raws, refs, textPin) {
  const checks = [], check = (id, pass) => checks.push({id,pass:!!pass});
  const eq = (a,b) => a.git_blob===b.git_blob && a.bytes===b.bytes && a.sha256===b.sha256;
  for(const [k,p] of Object.entries(refs)) check("identity:"+k,eq(textPin(raws[k]),p));
  const D=JSON.parse(raws.declarations),T=JSON.parse(raws.types),
    C=JSON.parse(raws.contracts),S=JSON.parse(raws.sdk),G=JSON.parse(raws.closure),
    A=JSON.parse(raws.actual116),I=JSON.parse(raws.delta),R=JSON.parse(raws.reuse);
  const names=D.declarations.filter(x=>!x.private).map(x=>x.qualified_name);
  const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("own:six-declarations",D.declarations.length===6);
  check("own:four-complete-types",T.types.length===4);
  check("own:source-audit-order",JSON.stringify(audits(raws.source))===JSON.stringify(names));
  check("own:driver-audit-order",JSON.stringify(audits(raws.driver))===JSON.stringify(names));
  check("own:exact-imports",JSON.stringify([...raws.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===
    JSON.stringify(["P196.OriginalMotifPrefixCycle","P196.OriginalMotifPositiveReturn"]));
  check("own:no-placeholder-or-native",!/\b(sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(
    raws.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .+$/gm,"")));
  for(const d of D.declarations) {
    check("decl:"+d.name+":slice",raws.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("decl:"+d.name+":header",d.full_declaration.startsWith(d.full_header));
    check("decl:"+d.name+":header-hash",eq(textPin(d.full_header),d.header_identity));
    check("decl:"+d.name+":body-hash",eq(textPin(d.full_declaration),d.declaration_identity));
  }
  const normalize=s=>s.replace(/\s+/g," ").trim();
  function sourceType(header,name) {
    const s=header.replace(new RegExp("^theorem "+name+"\\s*"),"");
    let depth=0;
    for(let i=0;i<s.length;i++) {
      if("({[".includes(s[i])) depth++;
      if(")}]".includes(s[i])) depth--;
      if(s[i]===":" && depth===0) return "∀ "+s.slice(0,i).trim()+", "+s.slice(i+1).trim();
    }
    throw Error("missing full source type "+name);
  }
  for(const t of T.types) {
    const d=D.declarations.find(x=>x.name===t.source_declaration_name);
    check("type:"+t.name+":source",!!d && t.full_header===d.full_header && t.full_declaration===d.full_declaration);
    check("type:"+t.name+":driver-slice",raws.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
    check("type:"+t.name+":driver-hash",eq(textPin(t.full_imported_example),t.example_identity));
    check("type:"+t.name+":quantified",normalize(sourceType(t.full_header,t.name))===normalize(t.complete_imported_type));
    check("type:"+t.name+":full-application",t.full_imported_example.endsWith("@"+t.qualified_name));
  }
  for(const d of I.documents) {
    let f=d.full_before_utf8;
    for(const e of d.sequential_regions) {
      check("inverse:"+d.kind+":"+e.offset_utf16+":before",f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
      f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length);
    }
    check("inverse:"+d.kind+":forward",f===d.full_after_utf8);
    for(const e of [...d.sequential_regions].reverse()) f=f.slice(0,e.offset_utf16)+e.before+f.slice(e.offset_utf16+e.after.length);
    check("inverse:"+d.kind+":reverse",f===d.full_before_utf8);
    check("inverse:"+d.kind+":current",d.full_after_utf8===raws[d.kind]);
  }
  for(const old of R.retained_declarations) {
    const d=D.declarations.find(x=>x.name===old.name);
    check("retained:"+old.name,!!d&&d.full_declaration===old.full_declaration);
  }
  for(const w of C.whole_suppliers) check("contract-whole:"+w.module,eq(textPin(w.full_source_utf8),w.source));
  for(const d of C.contracts) {
    const w=C.whole_suppliers.find(x=>x.module===d.module);
    check("contract:"+d.qualified_name+":source",!!w&&eq(w.source,d.source));
    check("contract:"+d.qualified_name+":slice",!!w&&w.full_source_utf8.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("contract:"+d.qualified_name+":header",d.full_declaration.startsWith(d.full_header));
    check("contract:"+d.qualified_name+":hash",eq(textPin(d.full_declaration),d.declaration_identity));
    check("contract:"+d.qualified_name+":public",!d.private);
  }
  for(const w of S.whole_sources) check("SDK-whole:"+w.module,eq(textPin(w.full_source_utf8),w.source));
  for(const d of S.contracts) {
    const w=S.whole_sources.find(x=>x.module===d.module);
    check("SDK:"+d.qualified_name+":slice",!!w&&w.full_source_utf8.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("SDK:"+d.qualified_name+":hash",eq(textPin(d.full_declaration),d.declaration_identity));
  }
  let qualified=0,pending=0;
  for(const n of G.nodes) {
    check("closure:"+n.module+":source",eq(textPin(n.full_source_utf8),n.source));
    check("closure:"+n.module+":imports",JSON.stringify([...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(n.imports));
    if(n.object) {
      qualified++;const p=A.providers.find(x=>x.module===n.module);
      check("closure:"+n.module+":qualified",!!p&&eq(p.source,n.source)&&eq(p.object,n.object));
    } else if(n.module!==G.root) {
      pending++;check("closure:"+n.module+":closed-pending",/PEER_CLOSED/.test(n.status)&&!!n.qualification.peer);
    }
  }
  check("closure:counts",G.nodes.length===21&&qualified===18&&pending===2);
  for(const e of G.edges) {
    check("edge:"+e.importer+":"+e.imported,G.topological_order.indexOf(e.imported)>=0&&G.topological_order.indexOf(e.imported)<G.topological_order.indexOf(e.importer));
  }
  check("reuse:projection-literal",R.projection.before===R.projection.after&&raws.source.includes(R.projection.after));
  check("scope:fixed-actual-prefix",raws.source.includes("certificate_return_initial_columns C i k q L 4 3 ha hentry hreturn hroom"));
  check("scope:fixed-actual-iteration",raws.source.includes("certificate_iterPairs_frame C i k q L ha hentry 4"));
  check("scope:returned-center",raws.source.includes("rw [hreturn] at hfinish"));
  check("scope:original-saturation",raws.source.includes("actual_saturated_prefix_return q L 4 ha hL hprefix hsaturated"));
  check("scope:unconditional-composition",raws.source.includes("P196.OriginalMotifPositiveReturn.positive_frame_return_nonempty\n      C i 2 4 (by decide) hreturn"));
  return {schema:"P196_ORIGINAL_MOTIF_FOUR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_ONLY":"FINDINGS",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{Lean:0,native:0,original_endpoints:0,refs:0}};
}
