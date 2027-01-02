function checkLiteralContinuationInputs(p,H){
 const records=[],eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
 const check=(name,pass)=>records.push({name,pass:!!pass});
 const c=JSON.parse(p.catalog),prov=JSON.parse(p.providers),pol=JSON.parse(p.policy),oldc=JSON.parse(p.old_catalog),oldm=JSON.parse(p.old_manifest),oldsum=JSON.parse(p.old_summary);
 const specs=JSON.parse(p.controller.match(/^TARGET_SPECS = json\.loads\(r'''([\s\S]*?)'''\)/m)[1]);
 const selected=[...p.controller.match(/^TARGET_SOURCES = \(([^\n]+)\)/m)[1].matchAll(/"([a-f0-9]{40})"/g)].map(m=>m[1]);
 const funcs={};const matches=[...p.controller.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];
 matches.forEach((m,i)=>funcs[m[1]]=p.controller.slice(m.index,i+1<matches.length?matches[i+1].index:p.controller.length));
 check("exact fixed source tuple",eq(selected,["6c50ae21375785baf7a50bb111901d632795f878","72f84996bd55006839ad1d316733b646d7b154b0"]));
 check("unchanged provider text",p.providers===p.old_providers);
 check("exact four copies and zero compiled additions",prov.count===4&&prov.accepted_pairs.length===4&&prov.compiled_proof_providers.length===0&&prov.native_inline_providers.length===0&&prov.donors.length===0);
 const available=new Set(prov.accepted_pairs.map(x=>x.module));let auditTotal=0;
 const excluded=[...p.controller.match(/^EXCLUDED_PRIOR_SOURCES = \(([^\n]+)\)/m)[1].matchAll(/"([a-f0-9]{40})"/g)].map(x=>x[1]);
 check("excluded-source tuple literal",eq(excluded,oldm.excluded_prior_source_ids));
 check("two current contracts, distinct statuses",pol.source_contracts.length===2&&eq(pol.original_terminal_statuses,["UNENTERED_INFRASTRUCTURE_STOP","UNENTERED_BLOCKED"]));
 for(let i=0;i<2;i++){
  const t=c.sources[i],s=specs[i],o=oldc.sources[i],contract=pol.source_contracts[i],name="target"+(i+1)+" ";
  check(name+"whole unchanged source text and identity",t.full_source_utf8===o.full_source_utf8&&eq(H(t.full_source_utf8),t.source_identity)&&eq(s.source,t.source_identity));
  check(name+"module/source/audit/scope/order predicate",t.module===s.module&&eq(t.exact_ordered_audit_names,s.audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1);
  check(name+"entry-kind/native-zero/original-index predicate",t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&contract.original_target_index===i+1&&contract.current_target_index===i+1);
  check(name+"exact distinct original status and binding predicate",t.original_zero_entry.original_status===contract.original_status&&contract.original_status===oldsum.targets[i].status&&t.original_zero_entry.original_native_entries===0&&eq(t.original_zero_entry.original_global_binding.identity,contract.original_binding_identity));
  check(name+"no provider shadowing",!available.has(t.module));
  const imports=[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  check(name+"literal import/path predicate",t.relative_source===t.module.replace(/\./g,"/")+".lean"&&eq(imports,t.imports)&&eq(t.imports,s.imports)&&t.imports.every(x=>!x.startsWith("P196.")||available.has(x)));
  const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  check(name+"actual grouped directive strings exclude trailing LF",eq(directives,t.literal_audit_directives)&&directives.every(x=>!x.endsWith("\n"))&&directives.length===s.audits.length);
  check(name+"complete inline/imported audit vector predicate",t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.audits.length&&eq(t.exact_ordered_imported_audit_names,s.audits)&&t.audit_bindings.length===s.audits.length);
  check(name+"actual public audit binding strings and identities",t.audit_bindings.every((b,k)=>b.declaration_visibility==="public"&&b.source_directive===directives[k]&&b.user_qualified_name===s.audits[k]&&b.qualified_name===s.audits[k]));
  check(name+"empty imported type-check scope",eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,s.type_checks)&&eq(s.type_checks,[]));
  const built="import "+t.module+"\n\n"+s.audits.map(n=>"#print axioms "+n+"\n").join("\n");
  check(name+"actual imported builder whole text and hash",built===t.imported_audit_source_utf8&&eq(H(built),t.imported_audit_source_identity));
  check(name+"unchanged audit/comment scanner acceptance",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
  check(name+"protected source set excludes selection",!excluded.includes(t.source_identity.git_blob)&&!oldm.never_enter_source_ids.includes(t.source_identity.git_blob)&&!oldm.legacy_unknown_source_ids.includes(t.source_identity.git_blob)&&!prov.accepted_pairs.some(q=>q.source.git_blob===t.source_identity.git_blob));
  const stripped=JSON.parse(JSON.stringify(t));stripped.entry_kind=o.entry_kind;delete stripped.original_zero_entry;
  check(name+"only authorized catalogue row metadata differs",eq(stripped,o));
  check(name+"full original binding contract and old plan retained",eq(JSON.parse(contract.original_binding_full_utf8).source,t.source_identity)&&eq(JSON.parse(contract.original_binding_full_utf8).direct_project_dependency_plan,contract.current_dependency_plan));
  available.add(t.module);auditTotal+=s.audits.length;
 }
 check("seven exact ordered audits",auditTotal===7&&eq(c.audit_vector,[4,3])&&eq(c.ordered_inline_audits,specs.flatMap(s=>s.audits))&&eq(c.ordered_imported_audits,specs.flatMap(s=>s.audits)));
 check("sole unchanged selected edge",eq(c.selected_target_dependencies,oldc.selected_target_dependencies)&&eq(c.selected_target_dependencies,pol.current_same_run_edges)&&c.selected_target_dependencies.length===1&&c.selected_target_dependencies[0].consumer_index===2&&c.selected_target_dependencies[0].provider_index===1);
 check("all four process helpers literal",["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"].every(n=>funcs[n]===p.process_helpers[n]));
 check("same provider validators/hydration/entry wait preserved",["validate_legacy_copy_catalog","hydrate_providers","await_root_bindings","preserve_initial_context"].every(n=>funcs[n]===p.base_functions[n]));
 check("unchanged native process limits/denials/builder",["run_process","limit_child","require_entry_budget","observe_http_failure","build_imported_audit","direct_dependency_plan","resolve_direct_dependencies","run_cohort"].every(n=>funcs[n]===p.base_functions[n]));
 check("old source loop audit predicate retained",funcs.preflight.includes('directives != target["literal_audit_directives"]')&&funcs.preflight.includes('build_imported_audit(target)'));
 check("original and continuation preflight paths before probe",funcs.preflight.indexOf("validate_zero_entry_evidence()")<funcs.preflight.indexOf("configure_deadline()")&&funcs.preflight.indexOf("read_original_zero_entry_authority(target)")<funcs.preflight.indexOf("assert_continuation_paths_absent()"));
 check("same-run parent resolved before local intent",funcs.reserve_original.indexOf("resolve_direct_dependencies(target)")<funcs.reserve_original.indexOf('path.open("xb")'));
 check("three continuation process revalidations",["compile","official_checker","imported_audit"].every(s=>funcs.revalidate_continuation_before_process.includes('"'+s+'"'))&&(funcs.check_target.match(/revalidate_continuation_before_process\(/g)||[]).length===3);
 check("actual admission cardinality expression fixed",funcs.root_file_creation_authority.includes("if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids))")&&!funcs.root_file_creation_authority.includes("len(ids) > 1"));
 check("per-source status in actual binding projection",funcs.root_binding_expected.includes('"status": authority["original_summary_row"]["status"]')&&!funcs.root_binding_expected.includes('"status": ZERO_ENTRY_POLICY["original_terminal_status"]'));
 const exactPaths=selected.map(s=>"/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/"+s+".json?ref=main");
 check("exact two literal added continuation routes",exactPaths.every(x=>funcs.api.includes('or path == "'+x+'"'))&&(funcs.api.match(/or path == "\/contents\/research\/checkpoints\/ffba-left-tail-verified52\/original_source_entry_continuations\//g)||[]).length===2);
 check("actual guard60 conservative reserve120",pol.per_native_guard_metadata_seconds===60&&funcs.configure_deadline.includes("3 * 120")&&funcs.revalidate_continuation_before_process.includes('ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]'));
 const copies=[...p.controller.matchAll(/^(?:EXPECTED_)?ZERO_ENTRY_POLICY = json\.loads\(r'''([\s\S]*?)'''\)/gm)].map(x=>JSON.parse(x[1]));
 check("both complete embedded policy copies exact",copies.length===2&&copies.every(x=>eq(x,pol)));
 return{schema:"LITERAL_TWO_CONTINUATION_ACTUAL_SOURCE_LOOP_AND_ASSEMBLY_CHECKS_V1",comparisons:records.length,records,failures:records.filter(x=>!x.pass),python_or_native_executed:false};
}
