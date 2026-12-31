function checkOriginalArithmeticGuard(a,H) {
 const checks=[]; const add=(name,ok)=>checks.push({name,ok:!!ok});
 const pinEq=(name,text,pin)=>{ const p=H.textPin(text); add(name,!!pin&&p.git_blob===pin.git_blob&&p.bytes===pin.bytes&&p.sha256===pin.sha256); };
 pinEq("subject whole source",a.source_text,a.subject.source);
 add("exact single Core import",a.imports.length===1&&a.imports[0]==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
 add("source-only status",a.status==="SOURCE_ONLY_UNCOMPILED");
 add("no source escape tokens",!(/\b(sorry|admit|native_decide)\b/.test(a.source_text)));
 add("no W20 dependency",!a.source_text.includes("W20")&&!a.graph.nodes.some(n=>n.module.includes("W20")));
 const rows=a.whole_provider_sources, names=new Set(rows.map(r=>r.module));
 add("thirteen original providers",rows.length===13&&names.size===13);
 const basis=JSON.parse(a.acceptance_bindings.document.accepted_basis.text);
 pinEq("accepted basis whole text",a.acceptance_bindings.document.accepted_basis.text,a.acceptance_bindings.document.accepted_basis.pin);
 for(const r of rows){
  pinEq("provider source "+r.module,r.source_text,r.source);
  const old=basis.records.find(x=>x.module===r.module);
  add("prior accepted provider "+r.module,!!old&&old.status==="EXACT_PREVIOUSLY_ACCEPTED_PAIR_REUSED");
  add("prior exact source "+r.module,!!old&&H.equal(old.source,r.source));
  add("prior exact object "+r.module,!!old&&H.equal(old.object,r.object));
  add("imports exact "+r.module,H.equal(r.imports,[...r.source_text.matchAll(/^import\s+([^\n]+)/gm)].map(x=>x[1].trim())));
  for(const m of r.imports) add("closed import "+r.module+" -> "+m,m==="Std"||names.has(m));
 }
 add("graph fourteen nodes",a.graph.nodes.length===14);
 add("graph fifteen project edges",a.graph.project_edges.length===15);
 add("graph one SDK edge",a.graph.sdk_edges.length===1&&a.graph.sdk_edges[0].to==="Std");
 const expected=[{from:a.subject.module,to:a.imports[0]},...rows.flatMap(r=>r.imports.filter(x=>x!=="Std").map(to=>({from:r.module,to})))];
 add("complete exact project edge multiset",H.equal(a.graph.project_edges,expected));
 add("forty own declarations",a.own_declarations.length===40);
 for(const d of a.own_declarations){
  add("own source pin "+d.name,H.equal(d.source,a.subject.source));
  pinEq("own declaration hash "+d.name,d.full_declaration,d.declaration_identity);
  add("own declaration physical span "+d.name,a.source_text.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));
  add("own complete header "+d.name,d.full_declaration.startsWith(d.full_type));
  add("own qualified namespace "+d.name,d.qualified_name==="P196.OriginalArithmeticGuard."+d.name);
 }
 add("thirty-one direct contracts",a.direct_defining_contracts.length===31);
 for(const d of a.direct_defining_contracts){
  const r=rows.find(x=>x.module===d.module);
  add("direct exact supplier "+d.qualified_name,!!r&&H.equal(r.source,d.source));
  add("direct physical span "+d.qualified_name,!!r&&r.source_text.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));
  pinEq("direct declaration hash "+d.qualified_name,d.full_declaration,d.declaration_identity);
  add("direct full type "+d.qualified_name,d.full_declaration.startsWith(d.full_type));
 }
 const printed=[...a.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 add("thirteen audits",printed.length===13&&a.audits.length===13);
 for(let i=0;i<a.audits.length;i++){
  const u=a.audits[i],d=a.own_declarations.find(x=>x.name===u.name);
  add("audit order "+i,u.name===printed[i]);
  add("audit public declaration "+i,!!d&&d.visibility==="public");
  add("audit exact qualification "+i,u.qualified_name==="P196.OriginalArithmeticGuard."+u.name);
 }
 for(const n of ["value_mod33_equals_foldedResidue33","residue33_iff_dvd11_not_mod3","G_iff_foldedResidue33","V_foldPrefix","ready_foldPrefix","stepWord_foldPrefix","value_stepWord","G_stepWord","G_original_closed"])add("required public endpoint "+n,a.own_declarations.some(d=>d.name===n&&d.visibility==="public"));
 const original=a.own_declarations.find(d=>d.name==="G_original_closed");
 add("original Admissible input",original.full_type.includes("(ha : Admissible L q)"));
 add("original target exact nextWidth/nextColumns",original.full_type.includes("G (foldPrefix (nextWidth q L) (nextColumns q L))"));
 add("arbitrary residue coefficients no Ready premise",!a.own_declarations.find(d=>d.name==="value_mod33_equals_foldedResidue33").full_type.includes("Ready"));
 const inv=a.addition_inverse.document;
 add("one-file addition",inv.operations.length===1&&inv.operations[0].before===null&&inv.operations[0].after===a.source_text);
 add("whole inverse exact",inv.reverse_operations.length===1&&inv.reverse_operations[0].before===a.source_text&&inv.reverse_operations[0].after===null);
 pinEq("inverse exact JSON",JSON.stringify(inv,null,2)+"\n",a.addition_inverse.pin);
 pinEq("work exact JSON",JSON.stringify(a.work.document,null,2)+"\n",a.work.pin);
 pinEq("binding packet exact JSON",JSON.stringify(a.acceptance_bindings.document,null,2)+"\n",a.acceptance_bindings.pin);
 pinEq("historical Core",a.source_context.historical_core_text,a.source_context.historical_core_pin);
 pinEq("renamed Core context",a.source_context.current_core_text,a.source_context.current_core_pin);
 add("Core import-only difference",a.source_context.historical_core_text.slice(a.source_context.historical_core_text.indexOf("\n"))===a.source_context.current_core_text.slice(a.source_context.current_core_text.indexOf("\n")));
 add("selected historical Core",rows.find(r=>r.module===a.imports[0]).source.git_blob===a.source_context.historical_core_pin.git_blob);
 add("all code execution counters zero",Object.entries(a.work.document.boundaries).filter(([k])=>/invocations|evaluations|ref_actions/.test(k)).every(([,v])=>v===0));
 return {schema:"P196_ORIGINAL_ARITHMETIC_GUARD_NUMERIC_STATIC_CHECKS_V1",subject:a.subject,check_count:checks.length,finding_count:checks.filter(x=>!x.ok).length,checks,execution_scope:"JSON/text/hash binding checks only. No Lean, source theorem, provider, certificate or controller evaluation."};
}
