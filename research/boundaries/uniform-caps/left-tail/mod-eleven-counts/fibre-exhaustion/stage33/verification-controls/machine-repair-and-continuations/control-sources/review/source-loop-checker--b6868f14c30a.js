// Static translation of the unchanged Python source-loop predicates.
function stage33MixedSourceLoop(input, identityOf) {
 const {controller, manifest:M, catalog, providers, snapshots, snapshotTexts}=input;
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[],builders=[],targets=[],clone=x=>JSON.parse(JSON.stringify(x));
 const ok=(topic,target,name,value)=>{if(typeof value!=="boolean")throw Error("Nonboolean predicate "+name);checks.push({topic,target,name,passed:value});};
 const same=(topic,target,name,a,b)=>ok(topic,target,name,eq(a,b));
 function embedded(name){const q=controller.match(new RegExp("^\\s*"+name+" = json\\.loads\\((\\\"[^\\n]*\\\")\\)$","m"));if(q)return JSON.parse(JSON.parse(q[1]));const t=controller.match(new RegExp("^\\s*"+name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)","m"));if(!t)throw Error("Missing embedded "+name);return JSON.parse(t[1]);}
 function tuple(name){const m=controller.match(new RegExp("^"+name+" = \\(([^\\n]*)\\)$","m"));if(!m)throw Error("Missing tuple "+name);return JSON.parse("["+m[1]+"]");}
 function strings(x){if(typeof x==="string")return[x];if(Array.isArray(x))return x.flatMap(strings);if(x&&typeof x==="object")return Object.values(x).flatMap(strings);return[];}
 const specs=embedded("TARGET_SPECS"),edges=embedded("expected_edges"),denial=embedded("DENIAL_SNAPSHOT_PINS"),excluded=tuple("EXCLUDED_PRIOR_SOURCES"),sourceOrder=tuple("TARGET_SOURCES");
 same("catalog",0,"schema",catalog.schema,"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1");
 same("catalog",0,"exact_five_targets",catalog.sources.length,5);same("catalog",0,"exact_five_specs",specs.length,5);
 same("catalog",0,"snapshot_pin_set",M.current_snapshots,denial);
 const allProviders=[...providers.accepted_pairs,...providers.compiled_proof_providers];
 same("catalog",0,"literal_23_copied_providers",allProviders.length,23);
 const available=allProviders.map(p=>p.module),seenModules=new Set(available),seenSources=new Set();
 same("catalog",0,"no_duplicate_provider_module",seenModules.size,23);
 same("catalog",0,"exact_excluded_prior_sources",M.excluded_prior_source_ids,excluded);
 const protectedIds=new Set([...M.never_enter_source_ids,...M.legacy_unknown_source_ids,...excluded,...allProviders.map(p=>p.source.git_blob)]);
 const snapshotValues={};
 for(const [name,pin]of Object.entries(denial)){
  same("snapshot",0,name+".full_text",identityOf(snapshotTexts[name]),pin);
  same("snapshot",0,name+".parsed",JSON.parse(snapshotTexts[name]),snapshots[name]);
  snapshotValues[name]=new Set(strings(snapshots[name]));
 }
 const fullName=/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
 function buildImported(t,index){
  const canonical=t.verification_scope==="EXISTING_CANONICAL_SOURCE_VALIDATION";
  const bindings=canonical?t.imported_api_bindings:t.audit_bindings;
  same("builder",index,"binding_count",bindings.length,t.expected_imported_audit_count);
  ok("builder",index,"canonical_inline_condition",!canonical||(t.audit_bindings.length===0&&t.expected_audit_count===0));
  const lines=["import "+t.module];if(bindings.some(b=>b.declaration_visibility==="private"))lines.push("import Lean.Elab.Print","import Lean.PrivateName");lines.push("");
  for(let j=0;j<bindings.length;j++){
   const b=bindings[j],user=b.user_qualified_name;ok("builder",index,"binding"+j+".identifier",fullName.test(user));
   let expected;
   if(b.declaration_visibility==="private"){
    ok("builder",index,"binding"+j+".private_noncanonical",!canonical);
    const n=b.name_construction;
    same("builder",index,"binding"+j+".private_construction",n,{api:"Lean.mkPrivateNameCore",main_module:t.module,private_prefix_numeric_component:0,user_name:user});
    expected="_private."+t.module+".0."+user;
    ok("builder",index,"binding"+j+".private_command",/^ffbaWholeCPrivateAudit[0-9]+_[0-9]+$/.test(b.imported_command_name));
    lines.push('macro "'+b.imported_command_name+'" : command => do',"  let id := Lean.mkIdent (Lean.mkPrivateNameCore `"+t.module+" `"+user+")","  `(#print axioms $id:ident)",b.imported_command_name,"");
   }else if(b.declaration_visibility==="public"){
    expected=user;
    if(canonical||t.imported_type_check_names.includes(expected)){same("builder",index,"binding"+j+".type_check",b.type_check_command,"#check @"+expected);lines.push("#check @"+expected);}
    lines.push("#print axioms "+expected,"");
   }else{ok("builder",index,"binding"+j+".supported_visibility",false);expected=null;}
   same("builder",index,"binding"+j+".resolved_name",b.qualified_name,expected);
  }
  const text=lines.join("\n");
  same("builder",index,"exact_reviewed_driver_text",text,t.imported_audit_source_utf8);
  same("builder",index,"exact_reviewed_driver_identity",identityOf(text),t.imported_audit_source_identity);
  same("builder",index,"exact_ordered_resolved_names",bindings.map(b=>b.qualified_name),t.exact_ordered_imported_audit_names);
  ok("builder",index,"canonical_type_order",!canonical||eq(t.imported_type_check_names,t.exact_ordered_imported_audit_names));
  builders.push({target:index,module:t.module,identity:identityOf(text),ordered_names:bindings.map(b=>b.qualified_name),full_text:text});
 }
 for(let i=0;i<catalog.sources.length;i++){
  const index=i+1,t=clone(catalog.sources[i]),s=specs[i],source=t.source_identity,module=t.module;
  for(const [name,a,b]of [
   ["module",module,s.module],["source_identity",source,s.source],["ordered_audits",t.exact_ordered_audit_names,s.audits],["verification_scope",t.verification_scope,s.verification_scope],["proof_claim",t.proof_claim,s.proof_claim],["predecessor",t.predecessor,s.predecessor],["original_catalog_sequence",t.original_catalog_sequence,null],["full_topological_sequence",t.full_topological_sequence,index]
  ])same("source_spec",index,name,a,b);
  const held=M.zero_entry_continuation_policy.source_contracts.filter(c=>eq(c.source,source));
  if(index>1){
   same("continuation",index,"unique_original_contract",held.length,1);
   same("continuation",index,"current_index",held[0].current_target_index,index);
   same("continuation",index,"entry_kind",t.entry_kind,"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION");
   same("continuation",index,"original_index",t.original_zero_entry.original_target_index,held[0].original_target_index);
   same("continuation",index,"original_binding_identity",t.original_zero_entry.original_global_binding.identity,held[0].original_binding_identity);
  }else{same("continuation",index,"fresh_entry_kind",t.entry_kind,"FRESH_ORIGINAL_FIRST_COMPILATION");}
  ok("source_path",index,"module_path",/^P196(?:\.[A-Za-z0-9_]+)+$/.test(module));
  ok("source_path",index,"no_module_shadowing",!seenModules.has(module));ok("source_path",index,"no_duplicate_source",!seenSources.has(source.git_blob));
  same("source_identity",index,"full_source_bytes",identityOf(t.full_source_utf8),source);
  same("imports",index,"relative_source",t.relative_source,module.replace(/\./g,"/")+".lean");
  same("imports",index,"reviewed_imports",t.imports,s.imports);
  ok("imports",index,"earlier_exact_dependency",t.imports.every(m=>!m.startsWith("P196.")||seenModules.has(m)));
  same("imports",index,"literal_import_lines",Array.from(t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),t.imports);
  const directives=Array.from(t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),m=>m[1]);
  same("audit_gate",index,"literal_directives",directives,t.literal_audit_directives);
  same("audit_gate",index,"literal_count",directives.length,s.audits.length);
  same("audit_gate",index,"expected_inline_count",t.expected_audit_count,s.audits.length);
  same("audit_gate",index,"expected_imported_count",t.expected_imported_audit_count,s.audits.length);
  same("audit_gate",index,"ordered_imported_names",t.exact_ordered_imported_audit_names,s.audits);
  same("audit_gate",index,"imported_api_empty",t.imported_api_bindings,[]);
  same("audit_gate",index,"imported_type_names",t.imported_type_check_names,s.type_checks);
  same("audit_gate",index,"bindings_count",t.audit_bindings.length,s.audits.length);
  ok("audit_gate",index,"all_public",t.audit_bindings.every(b=>b.declaration_visibility==="public"));
  same("paired_metadata",index,"binding_source_directives",t.audit_bindings.map(b=>b.source_directive),directives);
  ok("protection",index,"not_protected",!protectedIds.has(source.git_blob));
  ok("protection",index,"not_in_snapshots",Object.values(snapshotValues).every(v=>!v.has(source.git_blob)&&!v.has(source.sha256)));
  buildImported(t,index);
  ok("source_forbidden",index,"no_forbidden_construct",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8));
  ok("source_forbidden",index,"no_unplanned_command",!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
  Object.assign(t,{source,source_utf8:t.full_source_utf8,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names,max_original_compiler_entries:1});
  same("source_update",index,"max_original_compiler_entries",t.max_original_compiler_entries,1);
  same("source_update",index,"source_alias",t.source,t.source_identity);same("source_update",index,"source_utf8_alias",t.source_utf8,t.full_source_utf8);
  same("source_update",index,"audit_aliases",[t.audits,t.imported_audits],[s.audits,s.audits]);
  targets.push(t);seenModules.add(module);seenSources.add(source.git_blob);
 }
 same("post_loop",0,"exact_source_sequence",targets.map(t=>t.source.git_blob),sourceOrder);
 same("post_loop",0,"exact_four_edges",catalog.selected_target_dependencies,edges);
 same("post_loop",0,"audit_vector",catalog.audit_vector,[13,6,7,6,0]);
 same("post_loop",0,"flat_inline_audits",catalog.ordered_inline_audits,targets.flatMap(t=>t.audits));
 same("post_loop",0,"flat_imported_audits",catalog.ordered_imported_audits,targets.flatMap(t=>t.imported_audits));
 same("post_loop",0,"same_run_parent_policy",M.fresh_dependency_policy,"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN");
 same("post_loop",0,"final_module_union",seenModules.size,28);same("post_loop",0,"five_unique_sources",seenSources.size,5);
 return {schema:"P196_STAGE33_MIXED_PURE_SOURCE_LOOP_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.passed),builders,qualification:"Pure JavaScript translation of every literal per-source predicate, imported builder and post-loop predicate. Existing provider qualification is retained by byte-identical validators; no Python, Lean, controller, actual preflight or network action is executed."};
}
