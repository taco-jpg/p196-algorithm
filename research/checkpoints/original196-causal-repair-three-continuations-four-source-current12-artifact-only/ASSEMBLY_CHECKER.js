function checkCausalContinuationAssembly(D,H,builder){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const defs=s=>{const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,i+1<a.length?a[i+1].index:s.length)]));};
 ok("base exact identity",same(H(D.base),D.delta.base));ok("mixed exact identity",same(H(D.mixed),D.delta.mixed_process_basis));ok("selected exact identity",same(H(D.controller),D.delta.selected));
 const rebuilt=builder({base_controller:D.base,mixed_controller:D.mixed,config:D.config,old_scope:D.old_scope,zero_helper:D.helper},H);
 ok("builder complete code",rebuilt.code===D.controller);ok("builder complete delta",same(rebuilt.delta,D.delta));
 let f=D.base;for(const [i,s]of D.delta.spans.entries()){ok("delta forward occurrence "+i,f.split(s.before).length-1===s.occurrences);ok("delta before identity "+i,same(H(s.before),s.before_identity));ok("delta after identity "+i,same(H(s.after),s.after_identity));f=f.split(s.before).join(s.after);}ok("independent complete forward",f===D.controller);
 for(const [i,s]of D.delta.spans.slice().reverse().entries()){ok("delta inverse occurrence "+i,f.split(s.after).length-1===s.occurrences);f=f.split(s.after).join(s.before);}ok("independent complete inverse",f===D.base);
 const b=defs(D.base),c=defs(D.controller),x=defs(D.mixed),adapted=["api","check_target","main","preflight","read_root_binding","reserve_original","root_binding_expected","root_file_creation_authority","upload_package"],added=["validate_zero_entry_evidence","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"];
 ok("base63/current68 functions",Object.keys(b).length===63&&Object.keys(c).length===68);
 ok("exact added function set",same(Object.keys(c).filter(k=>!b[k]).sort(),added.slice().sort()));
 for(const name of Object.keys(b))ok("function partition "+name,adapted.includes(name)?b[name]!==c[name]:b[name]===c[name]);
 for(const name of ["check_target","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"])ok("executed mixed body "+name,c[name]===x[name]);
 ok("delegated helper complete",c.validate_zero_entry_evidence===D.helper);ok("helper delimiter newline",D.helper.endsWith("\n\n"));
 for(const name of ["run_process","hydrate_providers","validate_legacy_copy_catalog","validate_mod11_original_pass","validate_history_original_pass","preserve_initial_context","await_root_bindings","build_imported_audit"])ok("literal critical "+name,c[name]===b[name]);
 const p=D.providers,cat=D.catalog,m=D.manifest,policy=D.policy;
 ok("exact original copied catalogue",same(H(D.providers_text),D.old_manifest.provider_catalog)&&same(m.provider_catalog,D.old_manifest.provider_catalog));
 ok("twelve exact copied rows",p.count===12&&p.accepted_pairs.length===10&&p.compiled_proof_providers.length===2&&p.native_inline_providers.length===0&&p.donors.length===0);
 ok("source catalog bytes",same(H(D.catalog_text),m.source_catalog));ok("source order",same(cat.sources.map(t=>t.source_identity.git_blob),D.scope.selected_source_ids));ok("audit vector",same(cat.audit_vector,[17,22,6,6]));
 ok("zero policy full manifest literal",same(m.zero_entry_continuation_policy,policy)&&same(m.unentered_original_admissions,policy.source_contracts));
 ok("original19 pins",Object.keys(policy.pins).length===19);ok("original run types",typeof policy.original_run_id==="string"&&Number.isSafeInteger(policy.original_job_id));
 ok("current12 no donors",policy.current_context_count===12&&policy.current_donor_count===0);ok("current source catalog policy pin",same(policy.current_source_catalog,m.source_catalog));ok("old provider equals current copy base",same(policy.current_copy_base,m.provider_catalog)&&same(policy.pins.original_provider_catalog,m.provider_catalog));
 ok("continued exact set",same(policy.continued_target_indices,[2,3,4])&&same(policy.fresh_target_indices,[1]));ok("no recursive replay overwrite",policy.recursive_continuation===false&&policy.old_run_retry===false&&policy.old_global_file_overwrites===0&&policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1);
 const available=new Map(),nodes=[...p.accepted_pairs,...p.compiled_proof_providers],all=new Map(nodes.map(q=>[q.module,q]));
 for(const row of nodes){for(const imp of row.imports.filter(z=>z.startsWith("P196.")))ok("copied dependency "+row.module+" <- "+imp,available.has(imp));available.set(row.module,row);}
 const selected=new Map(),edges=[],unions=[];
 for(const [i,t]of cat.sources.entries()){
  ok("target"+(i+1)+" source full identity",same(H(t.full_source_utf8),t.source_identity));ok("target"+(i+1)+" module path",t.relative_source===t.module.replaceAll(".","/")+".lean");
  const imports=[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(v=>v[1]);ok("target"+(i+1)+" literal imports",same(imports,t.imports));
  const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(v=>v[1]);ok("target"+(i+1)+" exact directives",same(directives,t.literal_audit_directives)&&directives.length===D.scope.audit_vector[i]);
  ok("target"+(i+1)+" no forbidden code",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
  const audit="import "+t.module+"\n\n"+t.exact_ordered_imported_audit_names.map(q=>"#print axioms "+q).join("\n\n")+"\n";ok("target"+(i+1)+" exact imported builder",audit===t.imported_audit_source_utf8&&same(H(audit),t.imported_audit_source_identity));
  ok("target"+(i+1)+" audit binding counts",t.audit_bindings.length===D.scope.audit_vector[i]&&t.expected_audit_count===D.scope.audit_vector[i]&&t.expected_imported_audit_count===D.scope.audit_vector[i]);
  for(const q of t.audit_bindings)ok("public report "+q.qualified_name,q.declaration_visibility==="public"&&t.exact_ordered_audit_names.includes(q.qualified_name));
  const spec=D.config.specs[i];for(const [key,value]of Object.entries({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor}))ok("target"+(i+1)+" spec "+key,same(spec[key],value));
  const seen=new Set();function visit(mod){if(seen.has(mod))return;seen.add(mod);const q=all.get(mod);if(!q)throw Error("Missing owner "+mod);for(const imp of q.imports.filter(z=>z.startsWith("P196.")))visit(imp);}
  for(const imp of imports.filter(z=>z.startsWith("P196."))){ok("target"+(i+1)+" import available "+imp,available.has(imp)||selected.has(imp));visit(imp);if(selected.has(imp)){const parent=selected.get(imp);edges.push({consumer_index:i+1,provider_index:parent.i,module:imp,source:parent.t.source_identity,required_status:"REQUIRE_FULL_PASS"});}}
  const copied=[...seen].filter(q=>available.has(q));unions.push(copied.length);selected.set(t.module,{i:i+1,t});all.set(t.module,{imports,source:t.source_identity});
  ok("target"+(i+1)+" exact entry kind",t.entry_kind===(i===0?"FRESH_ORIGINAL_FIRST_COMPILATION":"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"));
  ok("target"+(i+1)+" not excluded",!D.config.excluded.includes(t.source_identity.git_blob)&&!m.never_enter_source_ids.includes(t.source_identity.git_blob)&&!m.legacy_unknown_source_ids.includes(t.source_identity.git_blob));
  if(i>0){const h=policy.source_contracts[i-1];ok("held"+(i+1)+" source/index",same(t.source_identity,h.source)&&h.current_target_index===i+1&&h.original_target_index===i+1&&h.original_native_entries===0);ok("held"+(i+1)+" exact old binding",same(H(h.original_binding_full_utf8),h.original_binding_identity));ok("held"+(i+1)+" distinct path",h.proposed_once_only_continuation_path!==h.original_global_path);}
 }
 ok("exact selected chain",same(edges,cat.selected_target_dependencies)&&same(edges,D.scope.selected_edges));ok("all copied closures twelve",same(unions,[12,12,12,12]));ok("all51 ordered audits",cat.ordered_imported_audits.length===51&&same(cat.ordered_imported_audits,cat.sources.flatMap(t=>t.exact_ordered_audit_names)));
 const additions=D.scope.selected_source_ids.slice(1).map(sha=>'        or path == "/contents/'+policy.continuation_entry_prefix+'/'+sha+'.json?ref=main"\n');
 let api=c.api;for(const [i,line]of additions.entries()){ok("fixed continuation route "+i,api.split(line).length-1===1);api=api.replace(line,"");}ok("api otherwise literal",api===b.api);
 ok("current markers exact",D.controller.includes('ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_CAUSAL12_FIRST_ENTRY_ADMISSIONS_V1 -->"')&&D.controller.includes('ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_CAUSAL12_FIRST_ENTRY_ADMISSIONS_V1 -->"'));
 ok("current 8field schema literal",c.root_file_creation_authority===x.root_file_creation_authority&&m.root_binding_details.admission_exact_keys.length===8);
 ok("before-process guard calls literal",c.check_target===x.check_target&&c.revalidate_continuation_before_process===x.revalidate_continuation_before_process);
 for(const key of ["runtime","checker","limits","allowed_axioms","preservation","publication_transport","maximum_artifacts","root_binding_wait_seconds","root_binding_max_polls","standard_object_catalog","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots"])ok("manifest inherited gate "+key,same(m[key],D.old_manifest[key]));
 ok("launcher unchanged",same(m.launcher_identity,D.old_manifest.launcher_identity));ok("controller manifest identity",same(H(D.controller),m.controller_identity));
 ok("workflow manifest identity",same(H(D.workflow),m.workflow_identity));ok("action manifest identity",same(H(D.action),m.action_identity));
 ok("freeze exactly three fields",same(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 return{schema:"CAUSAL_THREE_HELD_ASSEMBLED_AUTHOR_CHECKS_V1",status:"PASS",comparisons:checks.length,failures:0,checks,controller_spans:D.delta.spans.length,functions:{base:63,current:68,literal:54,adapted:9,added:5},copied_closures:unions,audit_vector:[17,22,6,6],actual_native_actions:0,original_endpoint_reads:0,source_claims:0};
}
