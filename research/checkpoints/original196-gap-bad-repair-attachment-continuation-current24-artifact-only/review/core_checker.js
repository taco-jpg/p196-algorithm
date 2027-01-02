function checkGapBadCurrent24(input,H) {
 const out=[],norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function ok(v,label){out.push({label,pass:v===true});if(v!==true)throw Object.assign(Error(label),{checks:out});}
 const ctrl=input.controller,base=input.baseline,cat=input.catalog,p=input.providers,m=input.manifest,policy=input.policy,rendered=input.rendered;
 const jconst=n=>{const a=ctrl.match(new RegExp("^"+n+" = json.loads\\((.*)\\)$","m"));if(!a)throw Error("missing exact JSON constant "+n);return JSON.parse(JSON.parse(a[1]));};
 const strconst=n=>{const a=ctrl.match(new RegExp("^"+n+" = (\\\".*\\\")$","m"));if(!a)throw Error("missing exact string "+n);return JSON.parse(a[1]);};
 const tuple=n=>{const a=ctrl.match(new RegExp("^"+n+" = \\((.*)\\)$","m"));if(!a)throw Error("missing tuple "+n);return [...a[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);};
 const funcs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,i+1<a.length?a[i+1].index:s.length)]));};
 const fn=funcs(ctrl),old=funcs(base),specs=jconst("TARGET_SPECS"),drivers=jconst("TYPED_DRIVER_SPECS"),diag=jconst("SOURCE_DIAGNOSTICS"),sources=tuple("TARGET_SOURCES"),continued=tuple("CONTINUED_SOURCES"),excluded=tuple("EXCLUDED_PRIOR_SOURCES");
 ok(eq(H(ctrl),m.controller_identity),"complete current controller binding");
 ok(eq(H(input.catalog_text),m.source_catalog)&&eq(JSON.parse(input.catalog_text),cat),"complete current source catalog binding");
 ok(eq(H(input.providers_text),m.provider_catalog)&&eq(JSON.parse(input.providers_text),p),"complete current copied catalog binding");
 ok(eq(jconst("ZERO_ENTRY_POLICY"),policy)&&eq(policy,m.zero_entry_continuation_policy)&&eq(H(JSON.stringify(policy,null,2)+"\n"),m.zero_entry_continuation_policy_identity),"literal current and historical policy embedded unchanged");
 ok(eq(jconst("ZERO_ENTRY_POLICY_PIN"),m.zero_entry_continuation_policy_identity),"exact policy identity constant");
 ok(strconst("PREFIX")===m.prefix&&strconst("CLAIM_MARKER")===m.claim_marker&&ctrl.includes("OWNER_ANCHOR = 8302706624\n")&&m.owner_anchor===8302706624,"live owner and namespace");
 ok(policy.original_owner_anchor===8297535583&&policy.original_run_id==="53272308018"&&policy.original_head==="88ef18c4f8116e131a5104be00f0c0854aeef00a","historical owner and run not renamed");
 ok(cat.sources.length===4&&specs.length===4&&eq(sources,cat.sources.map(t=>t.source_identity.git_blob)),"four exact ordered subjects");
 ok(eq(continued,["b832173d2245d747840f2706c2589c1295170d18"])&&eq(policy.continued_target_indices,[3])&&eq(policy.fresh_target_indices,[1,2,4]),"sole old4 current3 continuation");
 ok(p.count===24&&p.required_union===24&&p.unused_providers===0&&p.accepted_pairs.length===12&&p.compiled_proof_providers.length===12,"exact copied24 cardinality");
 ok(eq(p.accepted_pairs,input.old_providers.accepted_pairs)&&eq(p.compiled_proof_providers.slice(0,-1),input.old_providers.compiled_proof_providers),"original23 copied tuples remain byte-for-byte JSON records");
 ok(eq(p.compiled_proof_providers.at(-1),jconst("SAFE_PROVIDER_SPEC"))&&eq(jconst("SAFE_EVIDENCE_PINS"),input.safe_pins),"sole appended Safe provider and evidence");
 ok(p.topological_order.length===24&&eq(p.topological_order,[...p.accepted_pairs,...p.compiled_proof_providers].map(x=>x.module)),"topological copy order");
 const seen=new Map(),edges=[];for(const q of [...p.accepted_pairs,...p.compiled_proof_providers]){ok(!seen.has(q.module),"unique copied "+q.module);for(const n of q.imports)if(n.startsWith("P196.")){ok(seen.has(n),"copied dependency "+q.module+" <- "+n);edges.push({module:q.module,dependency:n});}else ok(n==="Std","standard-only external import");seen.set(q.module,q);}
 ok(eq(edges,p.project_edges)&&edges.length===29,"complete copied DAG29");
 const selected=new Map(cat.sources.map((t,i)=>[t.module,i+1])),plans=[];
 for(let i=0;i<cat.sources.length;i++){
  const t=cat.sources[i],s=specs[i],n=i+1;
  ok(eq(H(t.full_source_utf8),t.source_identity)&&eq(t.source_identity,s.source)&&t.module===s.module,"exact source bytes "+n);
  ok(t.relative_source===t.module.replaceAll(".","/")+".lean"&&eq(t.imports,s.imports)&&eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports),"source import/path "+n);
  ok(eq(t.exact_ordered_audit_names,s.audits)&&eq(t.exact_ordered_imported_audit_names,s.imported_audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&eq(t.full_imported_type_assertions,s.full_imported_type_assertions)&&t.full_topological_sequence===n,"source-loop complete metadata "+n);
  ok(t.native_entries_at_preparation===0&&(n===3?t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.original_catalog_sequence===4:t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.original_catalog_sequence===null),"exact fresh or held scope "+n);
  const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  ok(eq(directives,t.literal_audit_directives)&&directives.length===s.audits.length&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.imported_audits.length,"grouped no-LF inline directive "+n);
  ok(t.audit_bindings.length===directives.length&&eq(t.audit_bindings.map(x=>x.source_directive),directives)&&t.audit_bindings.every(x=>x.declaration_visibility==="public")&&eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,[])&&eq(s.type_checks,[]),"public audit bindings "+n);
  const d=drivers[t.module];ok(eq(d.bindings,t.audit_bindings)&&d.text===t.imported_audit_source_utf8&&eq(d.identity,t.imported_audit_source_identity)&&eq(H(d.text),d.identity),"actual literal full driver builder "+n);
  const ls=t.full_source_utf8.split("\n").flatMap((x,k)=>/^\s*#(?:eval|reduce|check)\b/.test(x)?[{line:k+1,text:x}]:[]);
  ok(eq(t.diagnostics,diag.sources[i])&&eq(ls,t.diagnostics.positions)&&eq(ls.map(x=>x.text),t.diagnostics.lines)&&ls.length===[0,0,6,0][i]&&ls.every(x=>x.text.startsWith("#check ")),"full diagnostic positions "+n);
  ok(!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!excluded.includes(t.source_identity.git_blob),"source scanner and exclusion "+n);
  const plan=t.imports.filter(x=>x.startsWith("P196.")).map(module=>{if(seen.has(module)){const q=seen.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:q.source,object:q.object}}const at=selected.get(module);ok(at<n,"same-run earlier selected dependency "+n);const q=cat.sources[at-1];return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:q.source_identity,target_index:at,ordered_audits:q.exact_ordered_audit_names,verification_scope:q.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};});plans.push(plan);
  ok(eq(plan,rendered.files[i].binding.direct_project_dependency_plan),"rendered plan matches actual resolver "+n);
 }

 ok(eq(cat.audit_vector,[1,11,2,5])&&eq(cat.full_imported_type_vector,[1,11,2,6])&&cat.ordered_inline_audits.length===19&&cat.ordered_imported_audits.length===19,"nineteen audits and twenty full types");
 ok(eq(jconst("SELECTED_DEPENDENCY_EDGES"),cat.selected_target_dependencies)&&eq(cat.selected_target_dependencies,policy.current_same_run_edges)&&eq(cat.selected_target_dependencies.map(e=>[e.consumer_index,e.provider_index]),[[3,2],[4,2]]),"exact two same-run edges");
 ok(eq(policy.source_contracts[0].current_dependency_plan,plans[2])&&policy.source_contracts[0].original_target_index===4&&policy.source_contracts[0].current_target_index===3,"held contract resolver boundary");
 for(const n of ["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process","check_target","reserve_original","read_root_binding","resolve_direct_dependencies","run_process","build_imported_audit"]){ok(fn[n]===old[n],"literal inherited executable guard "+n);}
 ok(fn.validate_safe_ancestry_original_pass.trim()===input.safe_validator.trim(),"whole checked Safe validator inserted exactly");
 ok(fn.validate_zero_entry_evidence.trim()===input.zero_helper.trim(),"whole checked held authority helper inserted exactly");
 ok(fn.preflight.includes('validate_zero_entry_evidence()\n    assert_continuation_paths_absent()'),"complete zero evidence precedes all claim absence checks and probe");
 ok(fn.validate_legacy_copy_catalog.includes('(SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)')&&fn.hydrate_providers.includes('(SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)'),"Safe qualification before graph grant and installation");
 ok(fn.hydrate_providers.includes('len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24')&&fn.await_root_bindings.includes('len(INITIAL_PROVIDER_MODULES) != 24')&&fn.validate_d434_original_pass.includes('PROVIDERS["count"] == 24'),"every live copied-count join is24");
 ok(fn.api.includes('or path == "/contents/"+CONTINUATION_PREFIX+"/b832173d2245d747840f2706c2589c1295170d18.json?ref=main"')&&fn.api.includes('if method != "GET" or payload is not None:'),"exact held-path GET allowance only");
 ok(fn.configure_deadline.includes("target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120")&&policy.per_native_guard_metadata_seconds===60,"actual60 and conservative120 continuation guard reserve");
 ok(fn.upload_package.includes('"original196-gap-bad-repair-attachment-continuation-current24-artifact-only-" + RUN + "-" + label'),"actual uploader current namespace");
 ok(input.workflow.includes(m.prefix+"/ACTIVATE.json")&&input.workflow.includes(m.prefix+"\n")&&input.workflow.includes("original196-gap-bad-repair-attachment-continuation-current24-artifact-only-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}-fallback"),"workflow ACTIVATE and fallback current namespace");
 ok(eq(m.runtime,input.original_manifest.runtime)&&eq(m.checker,input.original_manifest.checker)&&eq(m.limits,input.original_manifest.limits)&&m.cohort_budget_seconds===19800&&m.job_timeout_seconds===21600&&m.maximum_artifacts===16,"unchanged runtime/resource/artifact caps");
 ok(fn.api.includes("API_REQUESTS >= 750")&&fn.run_cohort.includes("API_REQUESTS + 150 > 750"),"unchanged request and entry reserve");
 ok(ctrl.indexOf("\nCONTINUATION_PREFIX =")<ctrl.indexOf("\nCONTINUATION_ENTRY_PREFIX = CONTINUATION_PREFIX\n"),"continuation alias declared after its value");
 for(const n of ["SAFE_PROVIDER_SPEC","SAFE_EVIDENCE_PINS","SAFE_COPY_VALIDATED","ZERO_ENTRY_POLICY_PIN","CONTINUATION_ENTRY_PREFIX"]){ok([...ctrl.matchAll(new RegExp("^"+n+" = ","gm"))].length===1,"single defined new global "+n);}

 const authority=fn.root_file_creation_authority;
 ok(authority.includes('if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):'),"actual Python admission cardinality predicate exactly extracted");
 ok(authority.includes('{"schema", "repository", "run_id", "run_attempt", "head", "manifest", "zero_entry_adoption", "entries"}')&&authority.includes('block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]'),"actual Python eight-field admission and zero adoption");
 const ids=rendered.admission.entries.map(e=>e.source_git_blob);
 const denied=a=>a.length>sources.length||a.length!==new Set(a).size||a.some(x=>!sources.includes(x));
 ok(ids.length===4&&!denied(ids)&&denied(ids.concat(ids[0]))&&denied(["0".repeat(40)]),"actual cardinality predicate accepts4 and rejects duplicate/unknown");
 ok(eq(rendered.files.map(x=>Object.keys(x.binding).length),[31,31,36,31])&&Object.keys(rendered.admission).length===8,"actual renderer binding and admission shapes");
 for(let i=0;i<4;i++){const f=rendered.files[i],t=cat.sources[i];ok(eq(H(f.content_utf8),f.content_identity)&&f.path===(i===2?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json","exact rendered path and full bytes "+(i+1));ok(f.binding.owner_anchor===8302706624,"live binding owner "+(i+1));}
 const held=rendered.files[2].binding,contract=policy.source_contracts[0];
 ok(held.original_run_authority.run_id===policy.original_run_id&&eq(held.original_run_authority.binding_identity,contract.original_binding_identity)&&held.original_run_authority.binding_commit===contract.original_binding_commit&&held.original_run_authority.original_native_entries===0&&held.original_run_authority.status==="UNENTERED_BLOCKED"&&held.recursive_continuation===false&&held.maximum_total_selected_source_native_entries===1,"complete held original authority remains zero and immutable");
 ok(rendered.raw_admission.split(strconst("ROOT_ADMISSION_BEGIN")).length===2&&rendered.raw_admission.split(strconst("ROOT_ADMISSION_END")).length===2,"exact unique current raw-admission delimiters");
 ok(input.budget.time.target_reserve_seconds===5620&&input.budget.time.final_reserve_seconds===1010&&19800-5620-1010===13170&&input.budget.artifacts.maximum_controller_outputs===11&&input.budget.artifacts.maximum_with_fallback===12,"deadline and artifact arithmetic");
 return {schema:"P196_GAP_BAD_KEYED_CURRENT24_ASSEMBLED_PREDICATE_CHECKS_V1",status:"PASS",comparisons:out.length,checks:out,qualification:"Pure JavaScript checks of exact saved records, actual Python source predicates and literal renderer output. No Python, Lean, workflow, source claim, original endpoint or payload acquisition executed.",mathematical_source_reproof:false};
}
