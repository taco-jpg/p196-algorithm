function p3PureSourceChecks(catalog,specs,manifest,providerModules,H){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(b,m)=>{if(!b)throw Error(m);};
 need(catalog.sources.length===3&&specs.length===3,"three sources");
 const expectedIds=specs.map(s=>s.source.git_blob);
 const sr=manifest.review_evidence.source_review;
 need(sr.status==="CLOSED_DISTINCT_ROOT_STRUCTURAL_SOURCE_REVIEW"&&sr.reviewer==="Root"&&same(sr.selected_source_ids,expectedIds)&&sr.peer&&Object.keys(sr.peer).sort().join(",")==="bytes,git_blob,sha256"&&sr.peer.bytes>0&&/^[0-9a-f]{40}$/.test(sr.peer.git_blob)&&/^[0-9a-f]{64}$/.test(sr.peer.sha256),"source peer required");
 const seen=new Set(providerModules),sourceSeen=new Set(),forbidden=new Set([...manifest.never_enter_source_ids,...manifest.legacy_unknown_source_ids,...manifest.excluded_prior_source_ids]);
 const receipts=[];
 for(let i=0;i<3;i++){
  const t=catalog.sources[i],s=specs[i],src=t.full_source_utf8;
  need(t.module===s.module&&same(t.source_identity,s.source)&&same(t.exact_ordered_audit_names,s.audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&same(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1,"source specification/order");
  need(/^P196(?:\.[A-Za-z0-9_]+)+$/.test(t.module)&&!seen.has(t.module)&&!sourceSeen.has(t.source_identity.git_blob),"module uniqueness");
  need(same(H.ident(src),t.source_identity),"source hash");
  need(t.relative_source===t.module.replaceAll(".","/")+".lean"&&same(t.imports,s.imports)&&t.imports.every(x=>!x.startsWith("P196.")||seen.has(x))&&same([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports),"imports");
  const dirs=[...src.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  need(same(dirs,t.literal_audit_directives)&&dirs.length===s.audits.length&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.audits.length&&same(t.exact_ordered_imported_audit_names,s.audits)&&same(t.imported_api_bindings,[])&&same(t.imported_type_check_names,s.type_checks)&&t.audit_bindings.length===s.audits.length&&t.audit_bindings.every(b=>b.declaration_visibility==="public"),"audit binding");
  need(!forbidden.has(t.source_identity.git_blob),"protected source");
  need(t.expected_audit_count===0&&t.expected_imported_audit_count===0&&same(t.audit_bindings,[])&&same(t.exact_ordered_audit_names,[])&&same(t.exact_ordered_imported_audit_names,[])&&same(t.imported_type_bindings,s.imported_type_bindings)&&same(t.imported_audit_source_identity,s.imported_driver),"exact structural type bindings");
  const text=s.driver_prefix+s.imported_type_bindings.map(b=>b.command).join("\n\n")+"\n\n"+s.driver_suffix;
  need(text===t.imported_audit_source_utf8&&same(H.ident(text),s.imported_driver),"complete type driver");
  need(!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(src),"forbidden construct");
  need(!/^\s*#(?:eval|reduce)\b/m.test(src),"forbidden evaluation");
  const diagnostics=[...src.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(x=>x[1]);
  need(same(diagnostics,s.diagnostic_directives)&&same(t.literal_diagnostic_directives,s.diagnostic_directives)&&same(t.ordered_diagnostic_names,s.diagnostic_names),"diagnostic whitelist");
  seen.add(t.module);sourceSeen.add(t.source_identity.git_blob);
  receipts.push({index:i+1,module:t.module,source:t.source_identity,imported_driver:H.ident(text),inline_axiom_reports:0,imported_axiom_reports:0,full_type_assertions:t.imported_type_bindings.length,diagnostics:diagnostics.length});
 }
 const edges=[];catalog.sources.forEach((t,i)=>catalog.sources.slice(0,i).forEach((p,j)=>{if(t.imports.includes(p.module))edges.push({consumer_index:i+1,provider_index:j+1,module:p.module,source:p.source_identity,required_status:"REQUIRE_FULL_PASS"});}));
 need(same(edges,catalog.selected_target_dependencies)&&same(catalog.audit_vector,[0,0,0])&&same(catalog.imported_full_type_vector,[63,42,60])&&same(catalog.ordered_inline_audits,[])&&same(catalog.ordered_imported_audits,[])&&manifest.fresh_dependency_policy==="REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN","final dependency policy");
 return receipts;
}
