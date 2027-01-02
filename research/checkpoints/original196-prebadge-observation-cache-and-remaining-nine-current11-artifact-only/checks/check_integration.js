function checkObservationNineIntegration(input,H){
 const checks=[],ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const c=input.catalog,p=input.providers,m=input.manifest,spec=input.specs,ctl=input.controller,drivers=input.drivers;
 ok(eq(H(input.catalog_text),m.source_catalog)&&eq(H(input.provider_text),m.provider_catalog),"complete current source and provider catalog identities");
 ok(eq(H(ctl),m.controller_identity)&&eq(H(input.renderer),m.root_binding_details.typed_renderer)&&eq(H(input.workflow),m.workflow_identity)&&eq(H(input.action),m.action_identity),"operative complete executable identities");
 ok(c.sources.length===9&&spec.length===9&&p.count===11&&p.accepted_pairs.length===6&&p.compiled_proof_providers.length===5&&p.unused_providers===0,"actual nine-source eleven-copy cardinality");
 ok(eq(m.review_evidence.source_review,input.source_review)&&eq(m.review_evidence.source_review.selected_source_ids,c.sources.map(t=>t.source_identity.git_blob)),"complete exact inherited closed source review mapping");
 ok(m.maximum_artifacts===24&&m.artifact_accounting.maximum_controller_artifacts===23&&m.artifact_accounting.maximum_modeled_controller_artifacts===21&&m.artifact_accounting.maximum_modeled_total_artifacts===22,"explicit reviewed artifact-cap adaptation");
 ok(eq(m.limits,{per_process_seconds:1200,address_space_bytes:8589934592,threads:1})&&m.cohort_budget_seconds===19800&&m.job_timeout_seconds===21600&&m.root_binding_wait_seconds===600&&m.root_binding_max_polls===20,"literal process wall and entry wait limits");
 const copied=p.accepted_pairs.concat(p.compiled_proof_providers),available=new Set(copied.map(q=>q.module)),seen=new Set(),protectedIds=new Set([...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...m.excluded_prior_source_ids,...copied.map(q=>q.source.git_blob)]);
 const types=[],audits=[],diags=[],edges=[];
 for(let i=0;i<9;i++){
  const t=c.sources[i],s=spec[i],src=t.full_source_utf8,d=drivers[t.module],id=t.source_identity;
  ok(t.module===s.module&&eq(id,s.source)&&eq(H(src),id),"exact source module and full bytes "+i);
  ok(t.relative_source===t.module.replaceAll(".","/")+".lean"&&eq(t.imports,s.imports)&&eq([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports)&&t.imports.every(x=>!x.startsWith("P196.")||available.has(x)),"actual source-loop path and imports "+i);
  ok(!available.has(t.module)&&!seen.has(id.git_blob)&&!protectedIds.has(id.git_blob),"fresh selected exclusion and no shadowing "+i);
  ok(eq(t.exact_ordered_audit_names,s.audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1&&t.native_entries_at_preparation===0&&t.entry_kind===s.entry_kind&&t.entry_kind==="FRESH_ORIGINAL","actual source-loop fresh scope and sequence "+i);
  const directives=[...src.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  ok(eq(directives,t.literal_audit_directives)&&directives.every(x=>!x.endsWith("\n"))&&directives.length===s.audits.length&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.audits.length&&eq(t.exact_ordered_imported_audit_names,s.audits),"actual grouped Python audit directive no-LF comparison "+i);
  ok(eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,s.type_checks)&&s.type_checks.length===0&&t.audit_bindings.length===s.audits.length&&eq(t.audit_bindings.map(b=>b.source_directive),t.literal_audit_directives)&&t.audit_bindings.every(b=>b.declaration_visibility==="public"&&b.user_qualified_name===b.qualified_name&&b.type_check_command==="#check @"+b.qualified_name&&eq(b.literal_typed_driver,s.imported_driver)),"actual audit and type-binding metadata "+i);
  ok(eq(t.imported_type_bindings,s.imported_type_bindings)&&eq(t.imported_audit_source_identity,s.imported_driver)&&eq(d.identity,s.imported_driver)&&eq(H(d.text),s.imported_driver)&&d.text===t.imported_audit_source_utf8,"complete original typed-driver identity "+i);
  ok(eq([...d.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[t.module])&&eq([...d.text.matchAll(/^[ \t]*(#print[ \t]+axioms[ \t]+\S+)[ \t]*$/gm)].map(x=>x[1]),s.imported_audits.map(n=>"#print axioms "+n))&&(d.text.match(/^example\b/gm)||[]).length===s.imported_type_bindings.length&&s.imported_type_bindings.every(b=>d.text.includes(b.command)),"actual full driver builder comparisons "+i);
  ok(s.imported_audits.every(n=>n.includes("."))&&!/^(?:theorem|def|abbrev|opaque)\s/m.test(d.text),"fully qualified literal reports without named wrapper aliases "+i);
  ok(!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(src)&&!/^\s*#(?:eval|reduce)\b/m.test(src),"literal source admission scanner "+i);
  const diag=[...src.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(x=>x[1]);
  ok(eq(diag,s.diagnostic_directives)&&eq(t.literal_diagnostic_directives,s.diagnostic_directives)&&eq(t.ordered_diagnostic_names,s.diagnostic_names),"actual exact diagnostic whitelist "+i);
  let di=0;
  const exactDiag=src.split(/\r?\n/).flatMap((line,n)=>/^[ \t]*#check/.test(line)?[{line:n+1,text:line.trim(),name:s.diagnostic_names[di++]}]:[]);
  ok(eq(exactDiag,t.diagnostics),"complete source diagnostic positions "+i);
  ok(new Set(s.imported_type_bindings.map(b=>b.qualified_name)).size===s.imported_type_bindings.length,"unique full type names "+i);
  for(let j=0;j<i;j++)if(t.imports.includes(c.sources[j].module))edges.push({consumer_index:i+1,provider_index:j+1,module:c.sources[j].module,source:c.sources[j].source_identity,required_status:"REQUIRE_FULL_PASS"});
  types.push(s.imported_type_bindings.length);audits.push(s.audits.length);diags.push(diag.length);available.add(t.module);seen.add(id.git_blob);
 }

 ok(eq(types,[73,148,274,1,4,4,4,4,19])&&types.reduce((a,b)=>a+b,0)===531&&eq(types,c.imported_full_type_vector),"complete531 full imported types");
 ok(eq(audits,[0,0,3,1,0,0,0,0,9])&&audits.reduce((a,b)=>a+b,0)===13&&eq(audits,c.audit_vector),"complete13 ordered audits");
 ok(eq(diags,[0,0,0,38,32,32,32,32,12])&&diags.reduce((a,b)=>a+b,0)===178&&eq(diags,c.source_diagnostic_vector),"complete178 exact diagnostics");
 ok(eq(edges,c.selected_target_dependencies)&&eq(edges,m.source_selection.selected_target_dependencies)&&edges.length===8,"exact same-run eight-edge chain");
 ok(eq(c.ordered_inline_audits,spec.flatMap(s=>s.audits))&&eq(c.ordered_imported_audits,spec.flatMap(s=>s.imported_audits)),"flattened qualified audit order");
 ok(ctl.includes('len(TARGETS) != 9 or len(TARGET_SPECS) != 9')&&ctl.includes('if len(PROVIDER_PINS) != 11 or len(INITIAL_PROVIDER_MODULES) != 11:')&&ctl.includes('if len(INITIAL_PROVIDER_MODULES) != 11:'),"actual source preflight hydration and await count predicates");
 ok(ctl.includes('if len(ids) > 9 or len(ids) != len(set(ids))')&&ctl.includes('if len(ARTIFACT_HISTORY) >= 23:'),"actual Python admission and artifact bounds");
 ok(ctl.includes('"expected_existing_api_type_checks": type_names')&&ctl.includes('"names": type_names')&&ctl.includes('"imported_api_type_checks": type_names')&&ctl.includes('"LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS"'),"actual runtime receipt and copied-child full-type accounting");
 const stem=m.prefix.split("/").pop();
 ok(ctl.includes('name = "'+stem+'-" + RUN + "-" + label')&&input.renderer.includes('artifact.name==="'+stem+'-"+String(run.id)+"-"+suffix')&&input.workflow.includes('name: '+stem+'-$'+'{{ github.run_id }}-$'+'{{ github.run_attempt }}-fallback')&&input.workflow.includes(m.prefix+"/ACTIVATE.json"),"live uploader renderer activation and fallback namespaces");
 const liveOwner=ctl.match(/^OWNER_ANCHOR = (\d+)$/m);
 ok(liveOwner&&Number(liveOwner[1])===m.owner_anchor&&m.owner_anchor===8302706624&&input.renderer.includes("m.owner_anchor===8302706624"),"actual live owner only");
 for(const fn of ["limit_child","run_process","assert_runtime_integrity","assert_provider_integrity","resolve_direct_dependencies","reserve_original","read_root_binding","configure_deadline","api","required_run","audit_output"]){
  ok(input.current_defs[fn]===input.base_defs[fn],"literal inherited process authority "+fn);
 }
 ok(input.current_defs.validate_observation_original_pass.trimEnd()===input.helpers.original.trimEnd(),"exact original-pair helper insertion");
 ok(input.current_defs.validate_observation_part01_physical_copy.trimEnd()===input.helpers.physical01.trimEnd()&&input.current_defs.validate_observation_part02_physical_copy.trimEnd()===input.helpers.physical02.trimEnd(),"exact two physical helper insertions");
 return{schema:"P196_OBSERVATION_NINE_ACTUAL_SOURCE_LOOP_INTEGRATION_V1",status:"PASS_STATIC_CURRENT_INPUTS",check_count:checks.length,checks,Python_executed:false,native_processes:0};
}
