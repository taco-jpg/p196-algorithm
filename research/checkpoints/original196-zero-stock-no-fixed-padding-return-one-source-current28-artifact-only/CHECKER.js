function pythonFunctionSpans(code) {
 const lines=code.split("\n"),starts=[];let offset=0;
 for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def ([A-Za-z0-9_]+)\(/);if(m)starts.push({name:m[1],line:i,start:offset});offset+=lines[i].length+1;}
 const out={};for(const s of starts){let end=s.line+1;while(end<lines.length){const line=lines[end];if(line.trim()&&!line.startsWith("#")&&!/^\s/.test(line))break;end++;}const text=lines.slice(s.line,end).join("\n")+"\n";out[s.name]={...s,end:s.start+text.length,text};}return out;
}
function pythonJSONConstant(code,name) {
 const re=new RegExp("^"+name+" = json\\.loads\\(r?('''|\\\"\\\"\\\")([\\s\\S]*?)\\1\\)","m"),m=code.match(re);
 if(m)return {value:JSON.parse(m[2]),start:m.index,before:m[0]};
 const one=code.match(new RegExp("^"+name+" = json\\.loads\\((\\\"(?:[^\\\"\\\\]|\\\\.)*\\\")\\)$","m"));
 if(one)return {value:JSON.parse(JSON.parse(one[1])),start:one.index,before:one[0]};
 throw Error("Missing exact JSON constant "+name);
}

function checkZeroStockControl(B,H,F){
 const rows=[],negatives=[],check=(name,ok,detail=null)=>{rows.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=k=>JSON.parse(B[k].text);
 for(const[k,v]of Object.entries(B))check("complete_identity:"+k,eq(H(v.text),v.identity));
 const M=J("manifest"),C=J("catalog"),P=J("providers"),D=J("delta"),U=J("union"),A=J("sourceAPI"),t=C.sources[0],code=B.controller.text;
 let forward=B.baseController.text;
 for(const [i,s]of D.spans.entries()){check("forward_span:"+i,forward.slice(s.offset,s.offset+s.before.length)===s.before);forward=forward.slice(0,s.offset)+s.after+forward.slice(s.offset+s.before.length);}
 check("complete_forward_identity",forward===code);
 let inverse=code;
 for(const s of [...D.spans].reverse()){if(inverse.slice(s.offset,s.offset+s.after.length)!==s.after)throw Error("inverse span");inverse=inverse.slice(0,s.offset)+s.before+inverse.slice(s.offset+s.after.length);}
 check("complete_inverse_identity",inverse===B.baseController.text);
 check("delta_identities",eq(D.baseline,B.baseController.identity)&&eq(D.current,B.controller.identity));
 const oldFns=pythonFunctionSpans(B.baseController.text),f=pythonFunctionSpans(code);
 const changed=["preflight","upload_package","root_file_creation_authority","main","validate_legacy_copy_catalog"];
 check("function_names_unchanged",eq(Object.keys(oldFns),Object.keys(f)));
 for(const n of Object.keys(oldFns))if(!changed.includes(n))check("literal_executed_function:"+n,oldFns[n].text===f[n].text);
 check("exact_five_adapted_functions",eq(Object.keys(oldFns).filter(n=>oldFns[n].text!==f[n].text).sort(),changed.slice().sort()));
 const specs=pythonJSONConstant(code,"TARGET_SPECS").value,drivers=pythonJSONConstant(code,"TYPED_DRIVER_SPECS").value,sr=pythonJSONConstant(code,"SOURCE_REVIEW_SPEC").value;
 check("singleton_cardinality",C.source_count===1&&C.sources.length===1&&specs.length===1&&M.source_selection.source_count===1);
 check("current_target_sources_tuple",code.includes('TARGET_SOURCES = ("'+t.source_identity.git_blob+'",)'));
 check("source_bytes_literal",eq(t.source_identity,B.source.identity)&&t.full_source_utf8===B.source.text&&eq(A.source,B.source.identity));
 check("driver_bytes_literal",t.imported_audit_source_utf8===B.driver.text&&eq(t.imported_audit_source_identity,B.driver.identity)&&eq(A.driver,B.driver.identity));
 check("source_peer_join",eq(J("sourcePeer").source,B.source.identity)&&eq(J("sourcePeer").driver,B.driver.identity)&&eq(sr.rows[0].peer,B.sourcePeer.identity)&&eq(sr.rows[0].complete_peer_API,B.sourcePeerAPI.identity)&&eq(sr.rows[0].peer_INDEX,B.sourcePeerIndex.identity));
 check("review_all_current_joins",eq(sr,M.review_evidence.source_review)&&eq(sr,C.source_review)&&eq(sr,J("sourceReview"))&&eq(sr.rows[0],t.source_review));
 const expectedSpec={module:t.module,source:t.source_identity,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names,imports:t.imports,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,type_checks:t.imported_type_check_names,full_imported_type_assertions:t.full_imported_type_assertions,diagnostic_directives:t.literal_diagnostic_directives,diagnostic_names:t.ordered_diagnostic_names,data_only:t.data_only};
 check("complete_source_loop_specification",eq(specs[0],expectedSpec));
 const dd=drivers[t.module];check("complete_driver_builder_tuple",eq(dd,{bindings:t.audit_bindings,text:B.driver.text,identity:B.driver.identity,full_type_assertions:t.full_imported_type_assertions}));
 check("fresh_original_selection",t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&t.full_topological_sequence===1&&t.predecessor===null&&!t.data_only);
 const imports=[...B.source.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 check("exact_source_imports",eq(imports,t.imports)&&eq(imports,A.complete_input.source_imports));
 check("exact_source_relative_path",t.relative_source===t.module.replaceAll(".","/")+".lean");
 const directives=B.source.text.split("\n").filter(l=>/^[ \t]*#print\s+axioms\s+\S+[ \t]*$/.test(l)).map(l=>l.trim());
 check("grouped_audit_directives_no_terminal_LF",eq(directives,t.literal_audit_directives)&&directives.length===2&&directives.every(x=>!x.includes("\n")));
 check("source_audit_names_in_exact_namespace",eq(directives.map(x=>t.module+"."+x.split(/\s+/).at(-1)),t.exact_ordered_audit_names));
 const imported=[...B.driver.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 check("two_fully_qualified_wrapper_reports",eq(imported,t.exact_ordered_imported_audit_names)&&imported.length===2&&imported.every(x=>x.startsWith(t.module+"Audit.")));
 check("public_audit_bindings_exact",t.audit_bindings.length===2&&t.audit_bindings.every((b,i)=>b.declaration_visibility==="public"&&b.user_qualified_name===t.exact_ordered_audit_names[i]&&b.qualified_name===b.user_qualified_name&&b.source_directive===directives[i]&&b.imported_wrapper_qualified_name===imported[i]&&eq(b.literal_typed_driver,B.driver.identity)));
 check("exact_four_full_types",t.full_imported_type_assertions.length===4&&t.full_imported_type_assertions.every(x=>B.driver.text.includes(x.command)&&x.command.startsWith(x.header)&&eq(H(x.command),x.command_identity)&&eq(H(x.header),x.header_identity)));
 check("two_anonymous_two_named_assertions",(B.driver.text.match(/^example\b/gm)||[]).length===2&&(B.driver.text.match(/^theorem\b/gm)||[]).length===2&&eq(t.imported_type_check_names,t.full_imported_type_assertions.map(x=>x.name)));
 check("no_new_diagnostics",(B.source.text.match(/^\s*#check/gm)||[]).length===0&&(B.driver.text.match(/^\s*#check/gm)||[]).length===0&&eq(t.literal_diagnostic_directives,[])&&eq(t.ordered_diagnostic_names,[]));
 check("source_forbidden_construct_guard",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(B.source.text)&&!/^\s*#(?:eval|reduce)\b/m.test(B.source.text));
 check("exact_type_and_audit_vectors",eq(C.audit_vector,[2])&&eq(C.imported_audit_vector,[2])&&eq(C.imported_full_type_vector,[4])&&eq(M.source_selection.inline_audit_vector,[2])&&eq(M.source_selection.imported_audit_vector,[2])&&eq(M.source_selection.imported_full_type_vector,[4]));
 check("no_selected_edges",eq(C.selected_target_dependencies,[])&&eq(M.source_selection.selected_target_dependencies,[]));
 const all=P.accepted_pairs.concat(P.compiled_proof_providers),mods=new Map(all.map(x=>[x.module,x])),seen=new Set();
 function visit(n){if(seen.has(n))return;const p=mods.get(n);if(!p)throw Error("missing "+n);seen.add(n);for(const q of p.imports)if(q.startsWith("P196."))visit(q);}
 for(const n of t.imports)if(n.startsWith("P196."))visit(n);
 check("independent_required_closure_nineteen",seen.size===19&&eq([...seen].sort(),A.complete_input.project_DAG.map(x=>x.module).sort()));
 check("nineteen_required_nine_retained",all.length===28&&U.required_union===19&&U.retained_unused===9&&U.required_owners.length===19&&U.retained_owners.length===9&&U.required_owners.every(x=>seen.has(x.module))&&U.retained_owners.every(x=>!seen.has(x.module)));
 for(const x of A.complete_input.project_DAG){const p=mods.get(x.module);check("required_owner:"+x.module,eq(p.source,x.source)&&eq(p.imports,x.imports));}
 check("providers_full_executed_catalog_literal",eq(B.providers.identity,J("basePrepared").provider_catalog)&&eq(M.provider_catalog,B.providers.identity));
 check("current_provider_count_vs_historical_catalog",P.count===28&&P.required_union===28&&P.unused_providers===0&&M.provider_policy.count===28&&M.provider_policy.required_union===19&&M.provider_policy.retained_unused===9);
 check("provider_current_scope_assertion",f.validate_legacy_copy_catalog.text.includes('M["provider_policy"]["required_union"] != 19')&&f.validate_legacy_copy_catalog.text.includes('M["provider_policy"]["retained_unused"] != 9'));
 check("accepted_import_available",t.imports.filter(x=>x.startsWith("P196.")).every(x=>mods.has(x)));
 check("source_not_copied_or_consumed",!all.some(p=>p.source.git_blob===t.source_identity.git_blob)&&!M.excluded_prior_source_ids.includes(t.source_identity.git_blob)&&!M.never_enter_source_ids.includes(t.source_identity.git_blob));
 check("old_four_sources_excluded",J("baseCatalog").sources.every(t0=>M.excluded_prior_source_ids.includes(t0.source_identity.git_blob)));
 check("zero_continuation_authority",eq(M.unentered_original_admissions,[])&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION");
 check("singleton_preflight_live_count",f.preflight.text.includes("len(TARGETS) != 1 or len(TARGET_SPECS) != 1"));
 check("copied_context_wait_is_twenty_eight",f.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 28"));
 check("literal_hydration_and_all_process_guards",["hydrate_providers","run_cohort","run_process","setup_runtime","build_imported_audit","await_root_bindings","read_root_binding","require_entry_budget","configure_deadline"].every(n=>!oldFns[n]||oldFns[n].text===f[n].text));
 const stem=M.prefix.split("/").at(-1);
 check("live_controller_prefix_ROOT_upload",code.includes('PREFIX = "'+M.prefix+'"')&&code.includes('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+stem+'-" + RUN)')&&f.upload_package.text.includes('name = "'+stem+'-" + RUN + "-" + label'));
 check("workflow_trigger_and_fallback_namespace",B.workflow.text.includes(M.prefix+"/ACTIVATE.json")&&B.workflow.text.includes(stem+"-${{ github.run_id }}-${{ github.run_attempt }}-fallback")&&B.workflow.text.includes(stem+'-" + os.environ["GITHUB_RUN_ID"]')&&B.workflow.text.includes(M.workflow_job_name));
 check("renderer_namespace_and_owner",B.renderer.text.includes(stem+'-"+String(run.id)')&&B.renderer.text.includes("m.owner_anchor===8308936759")&&M.owner_anchor===8308936759);
 check("manifest_all_runtime_identities",eq(M.controller_identity,B.controller.identity)&&eq(M.source_catalog,B.catalog.identity)&&eq(M.root_binding_details.typed_renderer,B.renderer.identity)&&eq(M.workflow_identity,B.workflow.identity)&&eq(M.action_identity,B.action.identity)&&eq(M.launcher_identity,B.baseLauncher.identity));
 const oldM=J("basePrepared");
 for(const k of ["runtime","checker","limits","allowed_axioms","preservation","root_binding_policy","global_source_entry_prefix","fresh_dependency_policy","maximum_artifacts","root_binding_wait_seconds","root_binding_max_polls","cohort_budget_seconds","job_timeout_seconds"])check("literal_gate:"+k,eq(M[k],oldM[k]));
 check("finite_budget_model",J("budget").per_target_reserve_seconds===5260&&J("budget").final_reserve_seconds===1010&&J("budget").entry_cutoff_after_job_start===13530&&J("budget").hard_total_artifact_cap===16&&J("budget").maximum_modeled_total_artifacts===6);
 check("three_native_gates_maximum",M.execution_budget.maximum_native_processes===3&&M.execution_budget.source_count===1);
 check("actual_source_stays_unentered",M.preparation.native_processes===0&&M.preparation.source_entry_claims===0&&M.preparation.ref_mutations===0&&M.preparation.accepted_provider_compiles===0);
 const render=Function(B.renderer.text+";return renderZeroStockOneAuthority;")();
 const baseInput={prepared_manifest:M,manifest:JSON.parse(F.frozen_manifest_utf8),manifest_utf8:F.frozen_manifest_utf8,manifest_identity:F.frozen_manifest_identity,catalog:C,catalog_utf8:B.catalog.text,providers:P,provider_catalog_utf8:B.providers.text,run:F.run,jobs:F.jobs,probe:F.probe,context:F.context,original_successes:F.original_successes};
 const out=render(baseInput,H);
 check("actual_renderer_fixture_reproduction",eq(out,F.output));
 check("one_31_field_binding",out.files.length===1&&Object.keys(out.files[0].binding).length===31);
 check("one_seven_field_admission",Object.keys(out.admission).length===7&&out.admission.entries.length===1&&out.admission.run_id===String(F.run.id)&&out.admission.run_attempt===1);
 check("binding_has_copied_cap_only",out.files[0].binding.direct_project_dependency_plan.length===1&&out.files[0].binding.direct_project_dependency_plan[0].kind==="COPIED_EXACT_PROVIDER"&&out.files[0].binding.direct_project_dependency_plan[0].source.git_blob==="0692c93f15b5126aa19731925ed20be868b6da77");
 check("fresh_path_exact",out.files[0].path===M.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json");
 const bound=Number(f.root_file_creation_authority.text.match(/if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):/)[1]);
 const admit=ids=>!(ids.length>bound||ids.length!==new Set(ids).size||ids.some(id=>id!==t.source_identity.git_blob));
 check("actual_Python_admission_predicate_translation",bound===1&&admit(out.admission.entries.map(x=>x.source_git_blob))&&!admit([t.source_identity.git_blob,t.source_identity.git_blob])&&!admit(["0".repeat(40)])&&!admit([t.source_identity.git_blob,"0".repeat(40)]));
 const schema=M.root_binding_details.current_admission_schema;
 check("one_delimiter_pair",out.raw_admission.split("<!-- "+schema+" -->").length===2&&out.raw_admission.split("<!-- /"+schema+" -->").length===2&&eq(JSON.parse(out.raw_admission.split("\n").slice(1,-1).join("\n")),out.admission));
 check("no_actions_in_fixture",out.repository_mutations_performed===0&&out.native_processes_performed===0&&F.synthetic===true);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const mutations=[
 ["second_original_success",x=>x.original_successes.push(clone(x.original_successes[0]))],
 ["wrong_owner",x=>x.manifest.owner_anchor=8211901373],
 ["wrong_run_attempt",x=>x.run.run_attempt=2],
 ["string_run_id",x=>x.run.id=String(x.run.id)],
 ["wrong_job_name",x=>x.jobs.jobs[0].name+="x"],
 ["expired_probe",x=>x.probe.expired=true],
 ["old_artifact_namespace",x=>x.probe.name="original196-even-zero-and-complete-raw-four-source-current28-artifact-only-"+x.run.id+"-audit-probe"],
 ["wrong_context_head",x=>x.context.workflow_run.head_sha="a".repeat(40)],
 ["source_SHA_update_argument",x=>x.original_successes[0].arguments.sha="a".repeat(40)],
 ["wrong_source_creation_path",x=>x.original_successes[0].arguments.path+=".retry"],
 ["two_file_creation_commit",x=>x.original_successes[0].full_creation_commit.files.push(clone(x.original_successes[0].full_creation_commit.files[0]))],
 ["wrong_created_blob",x=>x.original_successes[0].full_creation_commit.files[0].sha="b".repeat(40)],
 ["wrong_imported_review",x=>{x.manifest.review_evidence.source_review.rows[0].peer.git_blob="c".repeat(40);x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);}],
 ["extra_provider",x=>{x.providers.compiled_proof_providers.push(clone(x.providers.compiled_proof_providers[0]));x.provider_catalog_utf8=JSON.stringify(x.providers,null,2)+"\n";}],
 ["wrong_source_order",x=>{x.catalog.sources[0].source_identity.git_blob="d".repeat(40);x.catalog_utf8=JSON.stringify(x.catalog,null,2)+"\n";}],
 ["numeric_admission_ID_input",x=>x.original_successes[0].source_git_blob=123]
 ];
 for(const[name,mutate]of mutations){const x=clone(baseInput);mutate(x);let message=null;try{render(x,H);}catch(e){message=String(e.message);}if(!message)throw Error("accepted negative "+name);negatives.push({name,rejected:true,message});}
 return{schema:"P196_ZERO_STOCK_ONE_CURRENT28_CONTROL_CHECKS_V1",status:"EXACT_TEXT_PREDICATES_AND_JS_RENDERER_ONLY",python_executed:false,native_executed:false,total:rows.length,failed:0,rows,negative_total:negatives.length,negatives,function_inventory:{total:Object.keys(f).length,literal:Object.keys(f).length-changed.length,adapted:changed},typed:{binding_fields:[31],admission_fields:7},admission_predicate:"Exact Python len/uniqueness/membership expression translated to JavaScript and applied to actual synthetic renderer output."};
}