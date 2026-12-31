function checkCanonicalProvenance(A,C,Authority,Inv,Cache,H){
 const checks=[];const ck=(id,pass)=>checks.push({id,pass:!!pass});const eq=(a,b)=>H.equal(a,b),pin=H.textPin;
 const own=A.subjects[0],driver=A.public_type_drivers[0],by=new Map(C.modules.map(x=>[x.module,x]));
 const ids=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 ck("own_pin",eq(pin(own.source_text),ids(own.source)));ck("driver_pin",eq(pin(driver.source_text),ids(driver.source)));
 ck("own_module",own.module==="P196.OriginalArithmeticGuard.CanonicalEntryProvenance");ck("one_import",eq(own.imports,["P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant"]));
 ck("own_decl_count",A.own_declarations.length===9);ck("public_count",A.own_declarations.filter(x=>x.visibility==="public").length===6);ck("private_count",A.own_declarations.filter(x=>x.visibility==="private").length===3);
 const auditNames=[...own.source_text.matchAll(/^#print axioms (\S+)/gm)].map(x=>own.module+"."+x[1]);
 ck("source_audits",eq(auditNames,A.ordered_audits));ck("six_audits",auditNames.length===6);
 const da=[...driver.source_text.matchAll(/^#print axioms (\S+)/gm)].map(x=>own.module+"."+x[1]);ck("driver_audits",eq(da,auditNames));
 ck("child_namespace_driver",driver.source_text.includes("namespace "+own.module));ck("noncomputable_driver",driver.source_text.includes("noncomputable section"));
 ck("six_type_examples",(driver.source_text.match(/^example\b/gm)||[]).length===6);
 for(const d of A.own_declarations){
  ck("own_extent:"+d.name,own.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own_header_prefix:"+d.name,d.full_declaration.startsWith(d.full_header));
  ck("own_header_identity:"+d.name,eq(pin(d.full_header),d.header_identity));
  ck("own_decl_identity:"+d.name,eq(pin(d.full_declaration),d.declaration_identity));
  ck("own_pin_binding:"+d.name,eq(ids(d.source),ids(own.source)));
  if(d.visibility==="public"){
   ck("driver_exact_header:"+d.name,driver.source_text.includes(d.full_header.replace(/^theorem\s+\w+\s*/,"example ")+" :="));
   ck("driver_fulltype:"+d.name,eq(driver.public_types.find(x=>x.qualified_name===d.qualified_name)?.full_type,d.full_type));
  }
 }
 for(const d of A.direct_defining_contracts){
  const m=by.get(d.module);ck("contract_module:"+d.qualified_name,!!m);
  ck("contract_pin:"+d.qualified_name,m&&eq(ids(d.source),ids(m.source)));
  ck("contract_extent:"+d.qualified_name,m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("contract_header:"+d.qualified_name,d.full_declaration.startsWith(d.full_header));
  ck("contract_header_identity:"+d.qualified_name,eq(pin(d.full_header),d.header_identity));
  ck("contract_decl_identity:"+d.qualified_name,eq(pin(d.full_declaration),d.declaration_identity));
  ck("contract_public:"+d.qualified_name,d.visibility==="public");
 }
 ck("direct_count",A.direct_defining_contracts.length===38);
 ck("complete_type_let",A.own_declarations.find(x=>x.name==="canonical_replacement_fixed").full_header.includes("let z :=")&&A.own_declarations.find(x=>x.name==="canonical_replacement_fixed").full_header.endsWith("m = z"));
 const edges=[];for(const m of C.modules){
  ck("whole_pin:"+m.module,eq(pin(m.source_text),ids(m.source)));
  const im=[...m.source_text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]).filter(x=>x.startsWith("P196."));
  ck("imports:"+m.module,eq(im,m.imports.filter(x=>x.startsWith("P196."))));
  for(const p of im){ck("provider_present:"+m.module+"->"+p,by.has(p));edges.push({consumer:m.module,provider:p});}
 }
 const sort=x=>[...x].sort((a,b)=>(a.consumer+"|"+a.provider).localeCompare(b.consumer+"|"+b.provider));
 ck("graph_exact",eq(sort(edges),sort(C.graph)));ck("api_graph_exact",eq(C.graph,A.graph));ck("modules37",C.modules.length===37);ck("edges49",C.graph.length===49);
 const visiting=new Set(),done=new Set();let cycle=false;const visit=n=>{if(visiting.has(n)){cycle=true;return;}if(done.has(n))return;visiting.add(n);for(const e of edges.filter(x=>x.consumer===n))visit(e.provider);visiting.delete(n);done.add(n);};visit(own.module);
 ck("graph_acyclic",!cycle);ck("whole_reachable",done.size===37);
 const rows=[...Cache.restored_rows,...Cache.verified_new_guard_objects.map(x=>({module:x.module,...x.fresh}))];
 for(const p of Authority.providers){
  ck("actual_source_closure:"+p.module,eq(ids(by.get(p.module).source),ids(p.source)));
  ck("actual_cache_source:"+p.module,rows.some(r=>r.module===p.module&&eq(ids(r.source),ids(p.source))));
  ck("actual_cache_object:"+p.module,rows.some(r=>r.module===p.module&&eq(ids(r.source),ids(p.source))&&eq(ids(r.object),ids(p.object))));
 }
 ck("actual32",Authority.providers.length===32);ck("pending4",Authority.pending.length===4);
 for(const p of Authority.pending){ck("pending_source:"+p.module,eq(ids(by.get(p.module).source),ids(p.source)));ck("pending_not_actual:"+p.module,!Authority.providers.some(x=>x.module===p.module));}
 ck("authority_partition",Authority.providers.length+Authority.pending.length+1===C.modules.length);
 ck("inverse_two_additions",Inv.operations.length===2);
 for(const [i,o] of Inv.operations.entries()){ck("inverse_empty_"+i,o.before_text===""&&eq(pin(""),o.before));ck("inverse_after_"+i,eq(pin(o.after_text),o.after));ck("inverse_source_or_driver_"+i,o.after_text===(i===0?own.source_text:driver.source_text));}
 ck("no_unsafe_proof_tokens",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\b)/m.test(own.source_text));ck("no_eval",!/^#eval\b/m.test(own.source_text));
 const raw=A.own_declarations.find(x=>x.name==="saturated_canonical_provenance");
 ck("no_extra_size_premise",!raw.full_header.includes("3 ≤ m")&&!raw.full_header.includes("OddNearFull18At"));
 ck("specified_canonical_target",raw.return_type==="OddEntryProvenance C v m\n      (canonicalPredecessor (columns w) (width w) m)");
 const transfer=A.own_declarations.find(x=>x.name==="same_growing_image_provenance").full_declaration;
 for(const f of ["source_ready","source_accepted","source_guarded","image","terminal_width","terminal_run","first_edge","odd_stock_cases"])ck("all_provenance_fields:"+f,transfer.includes(f+" :="));
 const norm=A.own_declarations.find(x=>x.name==="original_canonical_provenance_normal_form").full_header;
 ck("same_P_subset_C",norm.includes("P.accepts v → C.accepts v"));ck("flat_or_growing",norm.includes("= 0) ∨")&&norm.includes("= 1 ∧"));ck("fixed_canonical",norm.includes("canonicalPredecessor (columns z) (width z) m = z"));
 ck("no_compile_claim",A.source_execution===0&&A.provider_replay===0&&A.trajectory_evaluation===0&&A.outside_Guard13===true);
 return {schema:"P196_CANONICAL_ENTRY_PROVENANCE_AUTHOR_CHECKS_V1",checks,total:checks.length,findings:checks.filter(x=>!x.pass),execution:{lean:0,source:0,provider:0,trajectory:0}};
}