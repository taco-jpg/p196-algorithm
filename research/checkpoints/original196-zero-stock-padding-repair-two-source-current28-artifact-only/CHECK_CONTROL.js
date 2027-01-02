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


function checkZeroPaddingControl(B,H,F){
 const rows=[],negatives=[],check=(name,ok,detail=null)=>{rows.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=k=>JSON.parse(B[k].text);
 for(const[k,v]of Object.entries(B))check("complete_identity:"+k,eq(H(v.text),v.identity));
 const M=J("manifest"),C=J("catalog"),P=J("providers"),D=J("delta"),U=J("union"),S=J("selection"),R=J("repair_API"),A=J("padding_API"),history=J("history"),code=B.controller.text;
 let fw=B.base_controller.text;for(const[i,s]of D.spans.entries()){check("forward_span:"+i,fw.slice(s.offset,s.offset+s.before.length)===s.before);fw=fw.slice(0,s.offset)+s.after+fw.slice(s.offset+s.before.length);}
 check("complete_forward_identity",fw===code);
 let inv=code;for(const s of [...D.spans].reverse()){if(inv.slice(s.offset,s.offset+s.after.length)!==s.after)throw Error("inverse span");inv=inv.slice(0,s.offset)+s.before+inv.slice(s.offset+s.after.length);}
 check("complete_inverse_identity",inv===B.base_controller.text);
 check("delta_identities",eq(D.baseline,B.base_controller.identity)&&eq(D.current,B.controller.identity));
 const old=pythonFunctionSpans(B.base_controller.text),f=pythonFunctionSpans(code),changed=["preflight","root_file_creation_authority","upload_package","main"];
 check("function_names_unchanged",eq(Object.keys(old),Object.keys(f)));
 for(const n of Object.keys(old))if(!changed.includes(n))check("literal_executed_function:"+n,old[n].text===f[n].text);
 check("only_four_adapted_bodies",eq(Object.keys(old).filter(n=>old[n].text!==f[n].text).sort(),changed.slice().sort()));
 const specs=pythonJSONConstant(code,"TARGET_SPECS").value,drivers=pythonJSONConstant(code,"TYPED_DRIVER_SPECS").value,sr=pythonJSONConstant(code,"SOURCE_REVIEW_SPEC").value;
 check("two_fresh_cardinality",C.source_count===2&&C.sources.length===2&&specs.length===2&&M.source_selection.source_count===2);
 check("fixed_source_order",eq(C.sources.map(t=>t.source_identity.git_blob),["11f6fbdeec44c08355439b76902144ae1b8926fa","0008ae42ae60fce0a9dece3dfa03f6c7ef06cc9f"]));
 check("current_target_tuple",code.includes("TARGET_SOURCES = ("+C.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+",)"));
 check("all_current_review_joins",eq(sr,M.review_evidence.source_review)&&eq(sr,C.source_review)&&eq(sr,J("sourceReview"))&&eq(sr,S.source_review));
 const materials=[{source:B.repair_source,driver:B.repair_driver,API:R,imports:C.sources[0].imports},{source:B.padding_source,driver:B.padding_driver,API:A,imports:A.complete_input.source_imports}];
 for(const[i,t]of C.sources.entries()){
  const z=materials[i],prefix="target"+(i+1)+":";
  check(prefix+"literal_source",eq(t.source_identity,z.source.identity)&&t.full_source_utf8===z.source.text&&eq(z.API.source,z.source.identity));
  check(prefix+"literal_driver",eq(t.imported_audit_source_identity,z.driver.identity)&&t.imported_audit_source_utf8===z.driver.text&&eq(z.API.driver,z.driver.identity));
  check(prefix+"source_peer_join",eq(t.source_review,sr.rows[i])&&eq(t.source_review.source,t.source_identity)&&eq(t.source_review.driver,t.imported_audit_source_identity)&&eq(t.source_review.peer,B[i===0?"repair_peer":"padding_peer"].identity));
  const spec={module:t.module,source:t.source_identity,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names,imports:t.imports,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,type_checks:t.imported_type_check_names,full_imported_type_assertions:t.full_imported_type_assertions,diagnostic_directives:t.literal_diagnostic_directives,diagnostic_names:t.ordered_diagnostic_names,data_only:t.data_only};
  check(prefix+"full_source_loop_spec",eq(spec,specs[i]));
  check(prefix+"full_driver_builder_tuple",eq(drivers[t.module],{bindings:t.audit_bindings,text:z.driver.text,identity:z.driver.identity,full_type_assertions:t.full_imported_type_assertions}));
  check(prefix+"fresh_original_zero",t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1&&!t.data_only);
  const imports=[...z.source.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  check(prefix+"imports_path",eq(imports,t.imports)&&eq(imports,z.imports)&&t.relative_source===t.module.replaceAll(".","/")+".lean");
  const directives=[...z.source.text.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  check(prefix+"actual_grouped_directives_no_LF",eq(directives,t.literal_audit_directives)&&directives.length===[2,7][i]&&directives.every(x=>!x.includes("\n")));
  check(prefix+"source_namespace",eq(directives.map(x=>t.module+"."+x.split(/\s+/).at(-1)),t.exact_ordered_audit_names));
  const imported=[...z.driver.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  check(prefix+"complete_wrapper_namespaces",eq(imported,t.exact_ordered_imported_audit_names)&&imported.length===[2,7][i]&&imported.every(x=>x.startsWith(t.module+"Audit.")));
  check(prefix+"exact_public_bindings",t.audit_bindings.length===[2,7][i]&&t.audit_bindings.every((b,j)=>b.declaration_visibility==="public"&&b.user_qualified_name===t.exact_ordered_audit_names[j]&&b.qualified_name===b.user_qualified_name&&b.source_directive===directives[j]&&b.imported_wrapper_qualified_name===imported[j]&&eq(b.literal_typed_driver,z.driver.identity)));
  check(prefix+"full_types",t.full_imported_type_assertions.length===[4,9][i]&&t.full_imported_type_assertions.every(x=>z.driver.text.includes(x.command)&&x.command.startsWith(x.header)&&eq(H(x.command),x.command_identity)&&eq(H(x.header),x.header_identity)));
  check(prefix+"anonymous_named_types", (z.driver.text.match(/^example\b/gm)||[]).length===2&&(z.driver.text.match(/^theorem\b/gm)||[]).length===[2,7][i]&&eq(t.imported_type_check_names,t.full_imported_type_assertions.map(x=>x.name)));
  check(prefix+"diagnostic_and_forbidden_guard",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(z.source.text)&&!/^\s*#(?:eval|reduce|check)\b/m.test(z.source.text)&&eq(t.literal_diagnostic_directives,[])&&eq(t.ordered_diagnostic_names,[]));
 }

 check("exact_two_type_audit_vectors",eq(C.audit_vector,[2,7])&&eq(C.imported_audit_vector,[2,7])&&eq(C.imported_full_type_vector,[4,9])&&eq(M.source_selection.inline_audit_vector,[2,7])&&eq(M.source_selection.imported_audit_vector,[2,7])&&eq(M.source_selection.imported_full_type_vector,[4,9]));
 const edge={consumer_index:2,provider_index:1,module:C.sources[0].module,source:C.sources[0].source_identity,required_status:"REQUIRE_FULL_PASS"};
 check("exact_one_same_run_edge",eq(C.selected_target_dependencies,[edge])&&eq(M.source_selection.selected_target_dependencies,[edge])&&eq(U.selected_target_dependencies,[edge]));
 const all=P.accepted_pairs.concat(P.compiled_proof_providers),mods=new Map(all.map(x=>[x.module,x])),selected=new Map(C.sources.map(t=>[t.module,t])),seen=new Set();
 function visit(n){if(selected.has(n)){for(const q of selected.get(n).imports)if(q.startsWith("P196."))visit(q);return;}if(seen.has(n))return;const p=mods.get(n);if(!p)throw Error("missing copied import "+n);seen.add(n);for(const q of p.imports)if(q.startsWith("P196."))visit(q);}
 for(const t of C.sources)visit(t.module);
 check("exact_nineteen_required_nine_retained",seen.size===19&&all.length===28&&U.required_union===19&&U.retained_unused===9&&U.required_owners.length===19&&U.retained_owners.length===9&&U.required_owners.every(x=>seen.has(x.module))&&U.retained_owners.every(x=>!seen.has(x.module)));
 check("literal_required_retained_rows",eq(U.required_owners,J("base_union").required_owners)&&eq(U.retained_owners,J("base_union").retained_owners));
 check("source_DAG_twenty_including_selected_supplier",A.complete_input.project_DAG.length===20&&eq(A.complete_input.project_DAG.filter(x=>x.module!==C.sources[0].module).map(x=>x.module).sort(),[...seen].sort()));
 for(const x of A.complete_input.project_DAG){const q=mods.get(x.module)||selected.get(x.module);check("owner:"+x.module,eq(q.source||q.source_identity,x.source||x.identity)&&eq(q.imports,x.imports));}
 check("executed28_provider_catalog_literal",eq(B.providers.identity,J("base_manifest").provider_catalog)&&eq(M.provider_catalog,B.providers.identity));
 check("copied_context_policy",P.count===28&&P.accepted_pairs.length===12&&P.compiled_proof_providers.length===16&&M.provider_policy.count===28&&M.provider_policy.required_union===19&&M.provider_policy.retained_unused===9&&M.provider_policy.full_union_after_all_selected_PASS===30);
 check("fresh_sources_not_initial_copies",C.sources.every(t=>!all.some(p=>p.source.git_blob===t.source_identity.git_blob)&&!M.excluded_prior_source_ids.includes(t.source_identity.git_blob)&&!M.never_enter_source_ids.includes(t.source_identity.git_blob)));
 const fail=J("failure_receipt"),disp=J("failure_disposition"),fs=J("failure_summary");
 check("actual_original_failure",fail.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&fail.verification_status===fail.status&&fail.invocations===1&&fail.stages.compile.exit_code===1&&fail.stages.compile.wall_timeout===false&&Object.keys(fail.stages).length===1&&!fail.object);
 check("original_failure_stdout",eq(fail.stages.compile.stdout_identity,B.failure_stdout.identity)&&fail.stages.compile.stdout===B.failure_stdout.text&&B.failure_stdout.text.includes("ih hrest hul hud"));
 check("Root_failure_join",eq(disp.receipt,B.failure_receipt.identity)&&eq(disp.source,fail.source)&&eq(disp.source_entry_binding,fail.original_entry.binding_identity)&&disp.source_creation_commit===fail.original_entry.commit&&disp.compile.invocations===1&&disp.accepted_objects===0&&disp.official_checker_invocations===0&&disp.imported_driver_invocations===0);
 check("failure_summary_join",String(fs.run_id)==="53347623722"&&fs.head===fail.source_commit&&fs.targets.length===1&&fs.targets[0].status===fail.status);
 check("historical_binding_bytes",eq(H(JSON.stringify(fail.original_entry.binding,null,2)+"\n"),fail.original_entry.binding_identity)&&Object.keys(fail.original_entry.binding).length===31&&eq(fail.original_entry.binding.controller,B.base_controller.identity)&&eq(fail.original_entry.binding.manifest,B.base_frozen.identity)&&fail.original_entry.binding.source.git_blob==="cadb9a7538955e6bcd71ab9bcd374d26ff736902");
 check("consumed_source_excluded_and_history_bound",M.excluded_prior_source_ids.includes(fail.source.git_blob)&&M.never_enter_source_ids.includes(fail.source.git_blob)&&eq(C.sources[0].predecessor,history)&&eq(sr.original_failure,history)&&eq(M.review_evidence.original_zero_stock_failure,B.history.identity)&&history.original_binding_held===true);
 check("repair_source_peer_tuple",eq(J("repair_peer").source,C.sources[0].source_identity)&&eq(J("repair_peer").driver,C.sources[0].imported_audit_source_identity));
 check("repair_delta_bound",eq(history.repair_delta,B.repair_delta.identity));
 check("no_continuation_or_failed_reentry",eq(M.unentered_original_admissions,[])&&C.sources.every(t=>t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION")&&history.original_endpoint_status==="CLOSED_NEVER_RECALL");

 check("actual_two_source_preflight",f.preflight.text.includes("len(TARGETS) != 2 or len(TARGET_SPECS) != 2")&&f.preflight.text.includes('CATALOG["audit_vector"] != [2,7]')&&f.preflight.text.includes('CATALOG["imported_full_type_vector"] != [4,9]'));
 check("exact28_wait_hydration",f.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 28")&&old.hydrate_providers.text===f.hydrate_providers.text);
 check("same_run_receipt_object_artifact_guards_literal",["resolve_direct_dependencies","direct_dependency_plan","run_cohort","run_process","build_imported_audit","read_root_binding","require_entry_budget","configure_deadline"].every(n=>old[n].text===f[n].text));
 const stem=M.prefix.split("/").at(-1);
 check("controller_uploader_namespace",code.includes('PREFIX = "'+M.prefix+'"')&&code.includes('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+stem+'-" + RUN)')&&f.upload_package.text.includes('name = "'+stem+'-" + RUN + "-" + label'));
 check("workflow_fallback_namespace",B.workflow.text.includes(M.prefix+"/ACTIVATE.json")&&B.workflow.text.includes(stem+"-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}-fallback")&&B.workflow.text.includes(stem+'-" + os.environ["GITHUB_RUN_ID"]')&&B.workflow.text.includes(M.workflow_job_name));
 check("renderer_namespace_owner",B.renderer.text.includes(stem+'-"+String(run.id)')&&B.renderer.text.includes("m.owner_anchor===8308936759")&&M.owner_anchor===8308936759);
 check("manifest_runtime_identities",eq(M.controller_identity,B.controller.identity)&&eq(M.source_catalog,B.catalog.identity)&&eq(M.root_binding_details.typed_renderer,B.renderer.identity)&&eq(M.workflow_identity,B.workflow.identity)&&eq(M.action_identity,B.action.identity)&&eq(M.launcher_identity,B.launcher.identity)&&eq(M.execution_budget.model,B.budget.identity));
 for(const k of ["runtime","checker","limits","allowed_axioms","preservation","root_binding_policy","global_source_entry_prefix","fresh_dependency_policy","maximum_artifacts","root_binding_wait_seconds","root_binding_max_polls","cohort_budget_seconds","job_timeout_seconds","read_only_route"])check("literal_limit:"+k,eq(M[k],J("base_manifest")[k]));
 check("finite_budget_model",J("budget").per_target_reserve_seconds===5260&&J("budget").final_reserve_seconds===1010&&J("budget").entry_cutoff_after_job_start===13530&&J("budget").hard_total_artifact_cap===16&&J("budget").maximum_modeled_total_artifacts===8&&M.execution_budget.maximum_native_processes===6&&M.execution_budget.source_count===2);
 check("unentered_author_status",M.preparation.native_processes===0&&M.preparation.source_entry_claims===0&&M.preparation.ref_mutations===0&&M.preparation.accepted_provider_compiles===0);
 const render=Function(B.renderer.text+";return renderZeroPaddingTwoAuthority;")();
 const baseInput={prepared_manifest:M,manifest:JSON.parse(F.frozen_manifest_utf8),manifest_utf8:F.frozen_manifest_utf8,manifest_identity:F.frozen_manifest_identity,catalog:C,catalog_utf8:B.catalog.text,providers:P,provider_catalog_utf8:B.providers.text,run:F.run,jobs:F.jobs,probe:F.probe,context:F.context,original_successes:F.original_successes};
 const out=render(baseInput,H);
 check("actual_renderer_fixture_reproduction",eq(out,F.output));
 check("two_31_field_bindings",out.files.length===2&&out.files.every(x=>Object.keys(x.binding).length===31));
 check("seven_field_two_entry_admission",Object.keys(out.admission).length===7&&out.admission.entries.length===2&&out.admission.run_id===String(F.run.id)&&out.admission.run_attempt===1);
 const plans=out.files.map(x=>x.binding.direct_project_dependency_plan);
 check("supplier_copied_cap_plan",plans[0].length===1&&plans[0][0].kind==="COPIED_EXACT_PROVIDER"&&plans[0][0].source.git_blob==="0692c93f15b5126aa19731925ed20be868b6da77");
 check("consumer_same_run_fresh_plan",plans[1].length===1&&plans[1][0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&plans[1][0].target_index===1&&eq(plans[1][0].source,C.sources[0].source_identity)&&plans[1][0].required_status==="REQUIRE_FULL_PASS"&&plans[1][0].object_resolution==="CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY");
 check("both_fresh_paths",out.files.every((x,i)=>x.path===M.global_source_entry_prefix+"/"+C.sources[i].source_identity.git_blob+".json"&&x.path!==history.global_binding_path));
 const bound=Number(f.root_file_creation_authority.text.match(/if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):/)[1]),ids=C.sources.map(t=>t.source_identity.git_blob);
 const admit=a=>!(a.length>bound||a.length!==new Set(a).size||a.some(x=>!ids.includes(x)));
 check("actual_Python_cardinality_vs_renderer",bound===2&&admit(out.admission.entries.map(x=>x.source_git_blob))&&admit(ids.slice(0,1))&&!admit([...ids,ids[0]])&&!admit([ids[0],ids[0]])&&!admit([ids[0],history.source.git_blob]));
 const schema=M.root_binding_details.current_admission_schema;
 check("exact_delimiter_pair",out.raw_admission.split("<!-- "+schema+" -->").length===2&&out.raw_admission.split("<!-- /"+schema+" -->").length===2&&eq(JSON.parse(out.raw_admission.split("\n").slice(1,-1).join("\n")),out.admission));
 check("fixture_action_counters_zero",out.repository_mutations_performed===0&&out.native_processes_performed===0&&F.synthetic===true);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const mutations=[
 ["third_original_success",x=>x.original_successes.push(clone(x.original_successes[0]))],
 ["wrong_owner",x=>x.manifest.owner_anchor=8211901373],
 ["wrong_run_attempt",x=>x.run.run_attempt=2],
 ["string_run_id",x=>x.run.id=String(x.run.id)],
 ["wrong_job_name",x=>x.jobs.jobs[0].name+="x"],
 ["expired_probe",x=>x.probe.expired=true],
 ["old_artifact_namespace",x=>x.probe.name=J("base_manifest").prefix.split("/").at(-1)+"-"+x.run.id+"-audit-probe"],
 ["wrong_context_head",x=>x.context.workflow_run.head_sha="a".repeat(40)],
 ["source_SHA_update_argument",x=>x.original_successes[0].arguments.sha="a".repeat(40)],
 ["wrong_source_creation_path",x=>x.original_successes[1].arguments.path+=".retry"],
 ["two_file_creation_commit",x=>x.original_successes[1].full_creation_commit.files.push(clone(x.original_successes[1].full_creation_commit.files[0]))],
 ["wrong_created_blob",x=>x.original_successes[1].full_creation_commit.files[0].sha="b".repeat(40)],
 ["wrong_imported_review",x=>{x.manifest.review_evidence.source_review.rows[1].peer.git_blob="c".repeat(40);x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);}],
 ["extra_provider",x=>{x.providers.compiled_proof_providers.push(clone(x.providers.compiled_proof_providers[0]));x.provider_catalog_utf8=JSON.stringify(x.providers,null,2)+"\n";}],
 ["wrong_source_order",x=>{x.catalog.sources.reverse();x.catalog_utf8=JSON.stringify(x.catalog,null,2)+"\n";}],
 ["numeric_admission_source_ID",x=>x.original_successes[0].source_git_blob=123]
 ];
 for(const[name,mutate]of mutations){const x=clone(baseInput);mutate(x);let message=null;try{render(x,H);}catch(e){message=String(e.message);}if(!message)throw Error("accepted negative "+name);negatives.push({name,rejected:true,message});}
 return{schema:"P196_ZERO_STOCK_PADDING_TWO_CURRENT28_CONTROL_CHECKS_V1",status:"EXACT_TEXT_PREDICATES_AND_JS_RENDERER_ONLY",python_executed:false,native_executed:false,total:rows.length,failed:0,rows,negative_total:negatives.length,negatives,function_inventory:{total:Object.keys(f).length,literal:Object.keys(f).length-changed.length,adapted:changed},typed:{binding_fields:[31,31],admission_fields:7},admission_predicate:"Exact Python len/uniqueness/membership expression translated to JavaScript and applied to actual synthetic renderer output."};
}
