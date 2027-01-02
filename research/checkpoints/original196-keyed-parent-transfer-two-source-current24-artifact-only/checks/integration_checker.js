function checkCurrentIntegration(I,H,U){
 const eq=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;const A=Object.keys(a).sort(),B=Object.keys(b).sort();return JSON.stringify(A)===JSON.stringify(B)&&A.every(k=>eq(a[k],b[k]));};
 const checks=[],ck=(name,x)=>checks.push({name,passed:x===true});
 const M=JSON.parse(I.manifest),C=JSON.parse(I.catalog),P=JSON.parse(I.providers),Z=JSON.parse(I.policy),B=JSON.parse(I.basis_manifest);
 const F=U.pythonFunctionSpans(I.controller),old=U.pythonFunctionSpans(I.basis_controller),c=n=>U.pythonJSONConstant(I.controller,n).value;
 const specs=c("TARGET_SPECS"),drivers=c("TYPED_DRIVER_SPECS"),diag=c("SOURCE_DIAGNOSTICS"),copy=[...c("WEIGHTED_PROVIDER_SPECS"),c("FACTOR_PROVIDER"),...c("COLLISION_COPIED_PROVIDERS").slice(0,1),...c("CURRENT17_COPIED_PROVIDERS").slice(1),...["MOD11_PROVIDER_SPEC","HISTORY_PROVIDER_SPEC","D434_PROVIDER_SPEC","PART01_PROVIDER_SPEC","PART02_PROVIDER_SPEC","BAD_PROVIDER_SPEC"].map(c)];
 ck("literal-compiled-row-construction",I.controller.includes("COMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1] + CURRENT17_COPIED_PROVIDERS[1:] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC, BAD_PROVIDER_SPEC]"));
 ck("manifest-identity-controller",eq(M.controller_identity,H(I.controller)));
 ck("manifest-catalogues",eq(M.source_catalog,H(I.catalog))&&eq(M.provider_catalog,H(I.providers)));
 ck("policy-identities",eq(M.zero_entry_continuation_policy_identity,H(I.policy))&&eq(M.zero_entry_continuation_policy,Z)&&eq(c("ZERO_ENTRY_POLICY"),Z)&&eq(c("ZERO_ENTRY_POLICY_PIN"),H(I.policy)));
 ck("policy-number-not-boolean",Z.old_global_file_overwrites===0&&I.renderer.includes("policy.old_global_file_overwrites===0"));
 ck("exact-runtime-checker-limits",eq(M.runtime,B.runtime)&&eq(M.checker,B.checker)&&eq(M.limits,B.limits)&&eq(M.limits,{address_space_bytes:8589934592,per_process_seconds:1200,threads:1}));
 ck("no-deadline-increase",M.cohort_budget_seconds===19800&&M.job_timeout_seconds===21600&&M.root_binding_wait_seconds===600&&M.root_binding_max_polls===20&&M.maximum_artifacts===16);
 ck("all-used-manifest-keys-bound",[...I.controller.matchAll(/\bM\["([^"]+)"\]/g)].every(x=>Object.hasOwn(M,x[1])));
 ck("source-count-two",C.source_count===2&&C.sources.length===2&&specs.length===2&&M.source_selection.count===2);
 ck("copy-count24",P.count===24&&P.required_union===24&&P.accepted_pairs.length===12&&copy.length===12&&eq(P.compiled_proof_providers,copy)&&P.native_inline_providers.length===0&&P.donors.length===0&&P.unused_providers===0);
 const op=JSON.parse(I.original_providers);
 ck("literal-original-first23",eq(P.accepted_pairs,op.accepted_pairs)&&eq(copy.slice(0,-1),op.compiled_proof_providers.slice(0,-1)));
 ck("Safe-excluded-Bad-appended",!copy.some(p=>p.module.endsWith(".HistoryTenBadSafeAncestry"))&&copy.at(-1).module==="P196.OriginalCountObserver.HistoryTenBadSingleton"&&eq(copy.at(-1),c("BAD_PROVIDER_SPEC")));
 ck("exact-Bad-evidence-globals",eq(c("BAD_EVIDENCE_PINS"),P.accepted_bad_singleton_copy_authority.original_evidence)&&eq(c("BAD_PHYSICAL_PINS"),P.accepted_bad_physical_pins));
 const rows=[...P.accepted_pairs,...copy],initial=new Set(),edges=[];
 for(const p of rows){ck("copy-topology/"+p.module,!initial.has(p.module)&&p.imports.filter(x=>x.startsWith("P196.")).every(x=>initial.has(x)));for(const d of p.imports.filter(x=>x.startsWith("P196.")))edges.push({module:p.module,dependency:d});initial.add(p.module);}
 ck("all30-copy-edges",edges.length===30&&eq(P.project_edges,edges));
 ck("only24-required-union",C.actual_selected_required_union===24&&C.retained_unused_providers===0&&M.provider_policy.required_union===24&&M.source_selection.full_union_after_all_PASS===26);
 const selected=new Map(C.sources.map((t,i)=>[t.module,[t,i+1]]));
 const closure=new Set();function visit(m){if(closure.has(m))return;const p=rows.find(p=>p.module===m)||selected.get(m)?.[0];if(!p)throw Error("Missing "+m);closure.add(m);p.imports.filter(x=>x.startsWith("P196.")).forEach(visit);}
 C.sources.forEach(t=>t.imports.filter(x=>x.startsWith("P196.")).forEach(visit));
 ck("actual-transitive-copy-union",rows.every(p=>closure.has(p.module))&&[...closure].filter(m=>initial.has(m)).length===24);
 const available=new Set(initial);
 for(let i=0;i<C.sources.length;i++){
  const t=C.sources[i],s=specs[i],d=drivers[t.module],label="source"+(i+1)+"/";
  ck(label+"exact-source-and-order",eq(H(t.full_source_utf8),t.source_identity)&&eq(t.source_identity,s.source)&&t.module===s.module&&t.full_topological_sequence===i+1&&t.native_entries_at_preparation===0);
  ck(label+"scope-and-predecessor",t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&eq(t.full_imported_type_assertions,s.full_imported_type_assertions));
  ck(label+"entry-kind",t.entry_kind===(i===0?"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION":"FRESH_ORIGINAL_FIRST_COMPILATION")&&t.original_catalog_sequence===(i===0?4:null));
  const imports=[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  ck(label+"imports-available",eq(imports,t.imports)&&eq(t.imports,s.imports)&&imports.filter(x=>x.startsWith("P196.")).every(m=>available.has(m))&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(m=>m[1]);
  ck(label+"grouped-no-LF-source-audits",eq(directives,t.literal_audit_directives)&&eq(directives,t.audit_bindings.map(b=>b.source_directive))&&directives.every(x=>!x.endsWith("\n"))&&directives.length===s.audits.length);
  ck(label+"full-inline-imported-name-vector",eq(t.exact_ordered_audit_names,s.audits)&&eq(t.exact_ordered_imported_audit_names,s.imported_audits)&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.imported_audits.length&&t.audit_bindings.every(b=>b.declaration_visibility==="public"));
  ck(label+"actual-literal-builder-predicate",eq(t.audit_bindings,d.bindings)&&t.imported_audit_source_utf8===d.text&&eq(t.imported_audit_source_identity,d.identity)&&eq(H(d.text),d.identity)&&eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,[])&&eq(s.type_checks,[]));
  ck(label+"exact-full-type-driver",t.full_imported_type_assertions.length===[6,4][i]&&t.imported_audit_source_utf8.startsWith("import "+t.module+"\n")&&!/^\s*#check\b/m.test(d.text));
  const ns=[],printed=[];for(const line of d.text.split("\n")){const n=line.match(/^\s*namespace\s+(\S+)\s*$/);if(n)ns.push(n[1]);else if(/^\s*end(?:\s+\S+)?\s*$/.test(line))ns.pop();const a=line.match(/^\s*#print\s+axioms\s+(\S+)\s*$/);if(a)printed.push(a[1].includes(".")?a[1]:[...ns,a[1]].join("."));}
  ck(label+"actual-namespace-expanded-audit-reports",eq(printed,t.exact_ordered_imported_audit_names));
  const positions=t.full_source_utf8.split(/\r?\n/).map((text,j)=>({line:j+1,text})).filter(r=>/^\s*#(?:eval|reduce|check)\b/.test(r.text));
  ck(label+"whole-diagnostics",eq(t.diagnostics,diag.sources[i])&&eq(t.diagnostics.source,t.source_identity)&&eq(positions,t.diagnostics.positions)&&eq(t.diagnostics.lines,[])&&positions.length===0);
  ck(label+"source-exclusions-and-forbidden-tokens",!M.excluded_prior_source_ids.includes(t.source_identity.git_blob)&&!rows.some(p=>p.source.git_blob===t.source_identity.git_blob)&&!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8));
  available.add(t.module);
 }
 ck("one-selected-edge",eq(C.selected_target_dependencies,c("SELECTED_DEPENDENCY_EDGES"))&&eq(C.selected_target_dependencies,Z.current_same_run_edges)&&eq(C.selected_target_dependencies.map(e=>[e.consumer_index,e.provider_index]),[[2,1]]));
 ck("audit-and-type-totals",eq(C.audit_vector,[5,3])&&eq(C.full_imported_type_vector,[6,4])&&eq(C.ordered_inline_audits,C.sources.flatMap(t=>t.exact_ordered_audit_names))&&eq(C.ordered_imported_audits,C.sources.flatMap(t=>t.exact_ordered_imported_audit_names)));
 ck("M-live-prior-status-equals-Python",F.preflight.text.includes('M["prior_source_current_disposition"] != "'+M.prior_source_current_disposition+'"')&&I.renderer.includes('m.prior_source_current_disposition==="'+M.prior_source_current_disposition+'"'));
 ck("typed-M-and-renderer",eq(M.root_binding_details.typed_renderer,H(I.renderer))&&eq(M.root_binding_details.source_binding_exact_field_counts,[36,31])&&M.root_binding_details.admission_exact_keys.length===8);
 ck("global-source-contents-first-continuation-allowance",F.api.text.includes('path == "/contents/"+CONTINUATION_PREFIX+"/b87bf2295d6699bb25c02b38ec8797bf7e65a0c7.json?ref=main"')&&!F.api.text.includes("b832173d2245d747840f2706c2589c1295170d18"));
 ck("b832-held-and-consumed-Bad-excluded",M.excluded_prior_source_ids.includes("b832173d2245d747840f2706c2589c1295170d18")&&M.excluded_prior_source_ids.includes("f66276ad5134aef8292251d85c426f079b8e161d"));
 const keep=["root_binding_expected","direct_dependency_plan","resolve_direct_dependencies","await_root_bindings","configure_deadline","build_imported_audit","check_target","reserve_original","run_process"];
 for(const n of keep)ck("literal-runtime/"+n,F[n].text===old[n].text);
 const process=["record_zero_entry_continuation","assert_original_zero_entry_authority","check_zero_entry_continuation_before_popen","finish_zero_entry_continuation"];
 // The exact process-guard names are supplied from the donor inventory.
 for(const n of I.processGuardNames)ck("literal-four-process-guards/"+n,F[n]&&old[n]&&F[n].text===old[n].text);
 ck("exact-helper-insertion/original",F.validate_bad_singleton_original_pass.text.trimEnd()===I.originalHelper.trimEnd());
 ck("exact-helper-insertion/physical",F.validate_bad_singleton_physical_copy.text.trimEnd()===I.physicalHelper.trimEnd());
 ck("exact-helper-insertion/zero",F.validate_zero_entry_evidence.text.trimEnd()===I.zeroHelper.trimEnd());
 ck("two-copy-flags-before-zero-authority",F.validate_legacy_copy_catalog.text.indexOf("validate_bad_singleton_physical_copy(bad_original)")>F.validate_legacy_copy_catalog.text.indexOf("validate_bad_singleton_original_pass()")&&F.preflight.text.indexOf("validate_zero_entry_evidence()")>F.preflight.text.indexOf("validate_legacy_copy_catalog()"));
 ck("Bad-bounded-copy-loader",F.hydrate_providers.text.includes('decoder.decompress(payload, transport["maximum_decoded_bytes"])')&&F.hydrate_providers.text.includes('or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()')&&F.hydrate_providers.text.includes('checked(obj, provider["object"], provider["module"] + " same original accepted object")')&&!F.hydrate_providers.text.includes("validate_safe_ancestry_original_pass"));
 ck("Bad-bound-is-byte-exact",copy.at(-1).transport.maximum_decoded_bytes===copy.at(-1).object.bytes+1&&copy.at(-1).transport.kind==="BOUNDED_ZLIB_GIT");
 const globals=["BAD_PROVIDER_SPEC","BAD_EVIDENCE_PINS","BAD_COPY_VALIDATED","BAD_PHYSICAL_VALIDATED","BAD_PROVIDER_SPECS","BAD_PHYSICAL_PINS","BAD_TRANSPORT_EXECUTIONS","ZERO_ENTRY_POLICY","ZERO_ENTRY_POLICY_PIN"];
 for(const n of globals)ck("exact-one-global-assignment/"+n,[...I.controller.matchAll(new RegExp("^"+n+"\\s*=","gm"))].length===1);
 ck("current24-hydrate-and-wait",F.hydrate_providers.text.includes("len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24")&&F.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 24"));
 ck("first-continuation-source-count",F.preflight.text.includes("len(TARGETS) != 2 or len(TARGET_SPECS) != 2")&&F.preflight.text.includes('CONTINUED_SOURCES != ("b87bf2295d6699bb25c02b38ec8797bf7e65a0c7",)'));
 const stem=M.prefix.split("/").pop();
 ck("live-uploader-namespace",F.upload_package.text.includes('name = "'+stem+'-" + RUN + "-" + label'));
 ck("workflow-current-paths",I.workflow.includes(M.workflow_job_name)&&I.workflow.includes(M.prefix+"/ACTIVATE.json")&&I.workflow.includes(stem+"-${{ github.run_id }}-${{ github.run_attempt }}-fallback")&&!I.workflow.includes("original196-gap-bad-repair-attachment-continuation-current24-artifact-only"));
 ck("inert-trigger-and-readonly-permissions",I.workflow.includes("timeout-minutes: 360")&&I.workflow.includes("contents: read\n  actions: read\n  issues: read")&&I.workflow.includes("cancel-in-progress: false")&&I.workflow.includes("overwrite: false")&&M.activation_policy.sole_added_activation_file===M.prefix+"/ACTIVATE.json");
 ck("launcher-literal",I.launcher===I.basis_launcher&&eq(M.launcher_identity,H(I.launcher)));
 ck("workflow-action-identities",eq(M.workflow_identity,H(I.workflow))&&eq(M.action_identity,H(I.action)));
 const budget=JSON.parse(I.budget);
 ck("budget-identity-and-counts",eq(M.execution_budget.model,H(I.budget))&&budget.native.maximum_selected_processes===6&&budget.artifacts.maximum_controller_outputs===7&&budget.artifacts.maximum_with_fallback===8&&budget.artifacts.unchanged_controller_cap===15&&budget.artifacts.unchanged_total_cap===16);
 ck("exact-deadline-arithmetic",budget.time.target_reserve_seconds===3*1200+2*710+120+120+3*120&&budget.time.final_reserve_seconds===1010&&budget.time.source_entry_cutoff_after_job_start===19800-5620-1010);
 ck("request-conservative-bound",budget.requests.conservative_fixed_preparation_hydration_bound===122+9+4+14+4+3&&M.read_only_route.fixed_preparation_hydration_read_bound===156&&budget.requests.unchanged_hard_cap===750&&budget.requests.unchanged_per_entry_reserve===150);
 ck("original-provider-proofs-not-executed",M.provider_policy.project_source_compiles===0&&M.provider_policy.project_source_replays===0&&M.preparation.native_processes===0&&M.preparation.python_fixture.status==="UNEXECUTED");
 for(const[k,base,text]of [["controller",I.basis_controller,I.controller],["renderer",I.basis_renderer,I.renderer]]){
  const d=JSON.parse(I[k+"Delta"]);let f=base;for(const o of d.operations){if(f.slice(o.start_utf16,o.start_utf16+o.before.length)!==o.before)throw Error(k+" forward");f=f.slice(0,o.start_utf16)+o.after+f.slice(o.start_utf16+o.before.length);}ck(k+"/exact-forward",f===text);
  for(const o of d.operations.slice().reverse()){if(f.slice(o.start_utf16,o.start_utf16+o.after.length)!==o.after)throw Error(k+" inverse");f=f.slice(0,o.start_utf16)+o.before+f.slice(o.start_utf16+o.after.length);}ck(k+"/exact-inverse",f===base);
 }
 return{schema:"KEYED_PARENT_TWO_CURRENT24_INTEGRATION_CHECKS_V1",status:checks.every(c=>c.passed)?"PASS":"FAIL",comparisons:checks.length,checks,python_executed:false,native_processes:0,source_claims:0,ref_mutations:0};
}
