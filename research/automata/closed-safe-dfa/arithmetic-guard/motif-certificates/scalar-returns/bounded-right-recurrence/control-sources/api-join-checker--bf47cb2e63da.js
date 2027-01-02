function checkBoundedRightIndependentAPI(J,H) {
 const checks=[]; const eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}); const ok=(label,x)=>checks.push({label,pass:!!x});
 const A=J.API, I=J.input, D=JSON.parse(I.documents.DECLARATIONS.raw),T=JSON.parse(I.documents.TYPES.raw),
 C=JSON.parse(I.documents.CLOSURE.raw),P=JSON.parse(I.documents.CONTRACTS.raw),S=JSON.parse(I.documents.SDK.raw),
 Q=JSON.parse(I.documents.QUALIFICATION.raw),R=JSON.parse(I.documents.REUSE.raw);
 const module=I.subject.module;
 eq("API.subject.module",A.subject.module,module);eq("API.subject.source",A.subject.source,I.source.pin);eq("API.subject.driver",A.subject.driver,I.driver.pin);
 eq("API.subject.full_source",A.subject.full_source_utf8,I.source.raw);eq("API.top.full_source",A.full_source_utf8,I.source.raw);eq("API.subject.full_driver",A.subject.full_driver_utf8,I.driver.raw);
 eq("API.own_declarations",A.own_declarations,D.declarations);eq("API.public_types",A.public_types,T.types);
 eq("API.type_packet",A.full_type_packet,I.document_pins.TYPES);
 eq("API.complete_driver.source",A.complete_public_type_driver.source,I.driver.pin);
 eq("API.complete_driver.text",A.complete_public_type_driver.full_driver_utf8,I.driver.raw);
 eq("API.complete_driver.types",A.complete_public_type_driver.types,T.types);
 eq("API.complete_driver.audits",A.complete_public_type_driver.audits,T.ordered_type_axiom_audits);
 eq("API.source_audits",A.source_axiom_commands,T.ordered_source_axiom_audits);eq("API.ordered_audits",A.ordered_axiom_audits,T.resolved_ordered_axiom_audits);
 for(const [key,doc,path] of [["complete_declarations","DECLARATIONS","declarations"],["used_defining_contracts","CONTRACTS","contracts"],["direct_defining_contracts","CONTRACTS","contracts"],["standard_library_contracts","SDK","contracts"]]) {
  eq("API."+key+".document",A[key].document,I.document_pins[doc]);eq("API."+key+".path",A[key].path,path);
 }
 for(const [key,doc] of [["dependency_closure","CLOSURE"],["current_qualification","QUALIFICATION"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["source_packet","WORK"],["WORK","WORK"]])eq("API."+key,A[key],I.document_pins[doc]);
 const declarations=H.contractDeclarations(I.source.raw);
 for(const t of A.public_types) {
  const d=declarations.find(d=>d.name===t.name),delimiter=d.full_declaration.indexOf(" := by");
  ok("type."+t.name+".final_proof_delimiter",delimiter>=0);
  const h=d.full_declaration.slice(0,delimiter).trimEnd();
  eq("type."+t.name+".independent_complete_header",t.complete_source_header,h);
  eq("type."+t.name+".independent_complete_type",t.complete_source_type,H.typeFromHeader(h));
  eq("type."+t.name+".source_slice",I.source.raw.slice(t.source_start_utf16,t.source_end_utf16),h);
  eq("type."+t.name+".source_bytes",H.utf8(I.source.raw.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  eq("type."+t.name+".source_end_bytes",H.utf8(I.source.raw.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq("type."+t.name+".driver_slice",I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq("type."+t.name+".imported_type",t.complete_imported_type,H.typeFromHeader(h));
 }
 const nested=A.public_types.find(t=>t.name==="infinite_scalar_bounded_right_full_return");
 eq("nested_let.source_count",(nested.complete_source_type.match(/\blet\b/g)||[]).length,2);
 eq("nested_let.driver_count",(nested.complete_imported_type.match(/\blet\b/g)||[]).length,2);
 ok("nested_let.full_final_edge_equality",nested.complete_source_type.endsWith("(∀ j (hj : j < p), v j hj = e (a+j))"));
 ok("nested_let.exact_original_edge_family",nested.complete_imported_type.includes("fun j _ => e (a+j)"));
 for(const [k,w] of Object.entries(J.current_authority)) {
  eq("authority."+k+".whole",I.authority[k].raw,w.raw);
  eq("authority."+k+".pin",I.authority[k].pin,w.pin);
  eq("API.authority."+k,A.current_authority[k],w.pin);
 }
 const providers=JSON.parse(J.current_authority.providers.raw).providers;
 eq("actual221.provider_count",providers.length,221);
 for(const n of C.nodes.filter(n=>n.module!==module)) {
  const ix=providers.findIndex(r=>r.module===n.module),row=providers[ix];
  eq("owner."+n.module+".locator_index",n.qualification.provider_index,ix);
  eq("owner."+n.module+".locator_path",n.qualification.path,"providers["+ix+"]");
  eq("owner."+n.module+".complete_row",n.qualification.full_provider_row,row);
  eq("owner."+n.module+".source",n.source,row.source);
  eq("owner."+n.module+".object",n.object,row.object);
 }
 for(const p of A.parents) {
  const n=C.nodes.find(n=>n.module===p.module);
  eq("API.parent."+p.module+".source",p.source,n.source);eq("API.parent."+p.module+".object",p.object,n.object);
  eq("API.parent."+p.module+".path",p.qualification_path,n.qualification.path);
  eq("API.parent."+p.module+".authority",p.authority,J.current_authority.providers.pin);
 }
 eq("API.parent_count",A.parents.length,2);eq("API.qualified_import_count",A.counts.qualified_parents,16);
 eq("API.pending_import_count",A.counts.pending_parents,0);eq("API.own_status",C.nodes.find(n=>n.module===module).status,"SOURCE_ONLY_UNCOMPILED");
 eq("API.subject_absent_actual221",providers.findIndex(r=>r.module===module),-1);
 eq("API.checker",A.static_checks.checker,J.author_checker);eq("API.input",A.static_checks.inputs,J.author_input);
 eq("API.input_parts",A.static_checks.input_parts,J.author_parts);eq("API.checks",A.static_checks.checks,J.author_checks);
 eq("API.reproduction_count",A.static_checks.comparisons,1505);eq("API.source_invocation_count",A.source_compiler_invocations,0);
 eq("API.driver_invocation_count",A.imported_driver_invocations,0);eq("API.native_invocation_count",A.native_invocations,0);
 eq("API.original_endpoint_count",A.original_endpoint_requests,0);eq("API.grid_count",A.grid_evaluations,0);eq("API.ref_count",A.ref_mutations,0);
 const X=J.SDK_supplement,alias=S.contracts[X.retained_contract_index],extra=X.additional_contract,owner=S.whole_sources.find(o=>o.module===extra.module);
 eq("SDK.alias.retained",X.retained_alias,alias);eq("SDK.alias.named_target",alias.full_declaration,"@[deprecated length_eq_zero_iff (since := \"2025-02-24\")]\nabbrev length_eq_zero := @length_eq_zero_iff");
 eq("SDK.alias.supplement_owner",extra.source,owner.source);eq("SDK.alias.supplement_url",extra.official_url,owner.official_url);
 eq("SDK.alias.supplement_slice",owner.full_source_utf8.slice(extra.source_start_utf16,extra.source_end_utf16),extra.full_declaration);
 eq("SDK.alias.supplement_start_byte",H.utf8(owner.full_source_utf8.slice(0,extra.source_start_utf16)).length,extra.source_start_byte);
 eq("SDK.alias.supplement_end_byte",H.utf8(owner.full_source_utf8.slice(0,extra.source_end_utf16)).length,extra.source_end_byte);
 eq("SDK.alias.supplement_header_hash",H.textPin(extra.full_header),extra.header_identity);eq("SDK.alias.supplement_declaration_hash",H.textPin(extra.full_declaration),extra.declaration_identity);
 eq("SDK.alias.supplement_full_type",extra.full_header,"@[simp] theorem length_eq_zero_iff : length l = 0 ↔ l = []");
 for(const [i,g] of S.generated_declaration_bindings.entries()) {
  const owners=g.owners||[g.owner];
  for(const o of owners)ok("SDK.generated."+i+"."+o+".exact_owner",S.contracts.some(c=>c.qualified_name===o||c.name===o));
 }
 const V=JSON.parse(J.API_assembly_inverse.raw),before=JSON.parse(V.before.raw),after=JSON.parse(V.after.raw);
 eq("API.inverse.whole_before_hash",H.textPin(V.before.raw),V.before.pin);
 eq("API.inverse.whole_after_hash",H.textPin(V.after.raw),V.after.pin);
 eq("API.inverse.current_pin",V.after.pin,J.API_pin);
 eq("API.inverse.current_whole",after,A);
 eq("API.inverse.kind",V.kind,"CORRECT_HISTORICAL_AUTHORITY_LOCATOR");
 eq("API.inverse.other_fields_literal",{...before,history:{...before.history,initial_authority:null}},{...after,history:{...after.history,initial_authority:null}});
 eq("API.inverse.corrected_authority",after.history.initial_authority,Q.historical_initial_authority);
 eq("API.inverse.source_literal",before.subject.source,after.subject.source);
 eq("API.inverse.driver_literal",before.subject.driver,after.subject.driver);
 eq("API.inverse.types_literal",before.public_types,after.public_types);
 eq("API.inverse.forward",{...before,history:{...before.history,initial_authority:after.history.initial_authority}},after);
 eq("API.inverse.backward",{...after,history:{...after.history,initial_authority:before.history.initial_authority}},before);
 return {schema:"P196_BOUNDED_RIGHT_DISTINCT_COMPLETE_API_JOIN_V1",comparison_count:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{native:0,compiler:0,original_endpoint_requests:0,source_edits:0,ref_mutations:0}};
}