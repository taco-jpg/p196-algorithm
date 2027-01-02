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


function checkPaddingRelative29(B,H,F){
 const rows=[],negatives=[],check=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=k=>JSON.parse(B[k].text),clone=x=>JSON.parse(JSON.stringify(x));
 for(const[k,v]of Object.entries(B))check("complete_identity:"+k,eq(H(v.text),v.identity));
 const M=J("manifest"),C=J("catalog"),P=J("providers"),D=J("delta"),U=J("union"),S=J("selection"),history=J("history"),code=B.controller.text,oldM=J("base_manifest"),oldP=J("base_providers");
 let forward=B.base_controller.text;
 for(const[i,s]of D.spans.entries()){check("exact_forward_span:"+i,forward.slice(s.offset,s.offset+s.before.length)===s.before);forward=forward.slice(0,s.offset)+s.after+forward.slice(s.offset+s.before.length);}
 check("full_forward",forward===code);let inverse=code;
 for(const s of [...D.spans].reverse()){if(inverse.slice(s.offset,s.offset+s.after.length)!==s.after)throw Error("inverse span");inverse=inverse.slice(0,s.offset)+s.before+inverse.slice(s.offset+s.after.length);}
 check("full_inverse",inverse===B.base_controller.text);
 check("delta_authorities",eq(D.baseline,B.base_controller.identity)&&eq(D.current,B.controller.identity));
 const old=pythonFunctionSpans(B.base_controller.text),f=pythonFunctionSpans(code),changed=["preflight","validate_legacy_copy_catalog","hydrate_providers","preserve_initial_context","await_root_bindings","root_file_creation_authority","upload_package","main"],added=["validate_original28_copy_catalog","validate_zero_stock_original_pass","validate_zero_stock_physical_copy"];
 check("exact_function_inventory",eq(Object.keys(f).sort(),Object.keys(old).concat(added).sort()));
 for(const n of Object.keys(old))if(!changed.includes(n))check("literal_executed_body:"+n,old[n].text===f[n].text);
 check("only_eight_inherited_adaptations",eq(Object.keys(old).filter(n=>old[n].text!==f[n].text).sort(),changed.slice().sort()));
 const expected28=old.validate_legacy_copy_catalog.text.replace("def validate_legacy_copy_catalog():","def validate_original28_copy_catalog():").replace("    expected = CURRENT28_PROVIDER_SPECS\n",'    M, _ = pinned_json(ORIGINAL28_MANIFEST_PIN, "Actual original current28 frozen manifest")\n    PROVIDERS, _ = pinned_json(ORIGINAL28_CATALOG_PIN, "Literal original current28 copied catalog")\n    expected = CURRENT28_PROVIDER_SPECS\n');
 check("original28_exact_body_and_two_local_bindings",f.validate_original28_copy_catalog.text===expected28);
 check("original_helper_literal",f.validate_zero_stock_original_pass.text===B.copy_original_helper.text);
 check("physical_helper_literal",f.validate_zero_stock_physical_copy.text===B.copy_physical_helper.text);
 const V=n=>pythonJSONConstant(code,n).value,old28=oldP.accepted_pairs.concat(oldP.compiled_proof_providers),zero=J("copy_provider"),policy=J("copy_policy"),all=P.accepted_pairs.concat(P.compiled_proof_providers);
 check("literal_current28_constant",eq(V("CURRENT28_PROVIDER_SPECS"),old28));
 check("literal_old28_rows_plus_exact_zero",all.length===29&&eq(all.slice(0,28),old28)&&eq(all[28],zero));
 check("live_current29_constant_expression",code.includes("CURRENT29_PROVIDER_SPECS = CURRENT28_PROVIDER_SPECS + [ZERO_PROVIDER_SPEC]"));
 for(const[n,v]of Object.entries({ZERO_PROVIDER_SPEC:zero,ZERO_COPY_POLICY:policy,ZERO_COPY_POLICY_PIN:B.copy_policy.identity,ZERO_ORIGINAL_PINS:policy.original_pins,ZERO_PHYSICAL_PINS:policy.physical_pins,ORIGINAL28_MANIFEST_PIN:B.base_frozen.identity,ORIGINAL28_CATALOG_PIN:B.base_providers.identity}))check("exact_constant:"+n,eq(V(n),v));
 check("live29_authorities",eq(V("CURRENT29_COPY_AUTHORITY_PINS"),P.authorities)&&eq(P.authorities,M.provider_policy.authorities));
 check("installed29_qualified_counts",P.count===29&&P.required_union===29&&P.unused_providers===0&&P.accepted_pairs.length===12&&P.compiled_proof_providers.length===17&&P.native_inline_providers.length===0&&P.donors.length===0);
 check("copy_runtime_literal",eq(P.runtime,oldP.runtime));
 check("copy_byte_totals",P.source_bytes===all.reduce((n,p)=>n+p.source.bytes,0)&&P.object_bytes===all.reduce((n,p)=>n+p.object.bytes,0)&&M.provider_policy.source_bytes===P.source_bytes&&M.provider_policy.object_bytes===P.object_bytes);
 const byModule=new Map(all.map(p=>[p.module,p])),ordered=new Set(),edges=[];
 for(const p of all){check("copied_topology:"+p.module,!ordered.has(p.module)&&p.imports.every(i=>i.startsWith("P196.")?ordered.has(i):["Std","Lean.Elab.Command"].includes(i)));for(const i of p.imports.filter(i=>i.startsWith("P196.")))edges.push({module:p.module,dependency:i});ordered.add(p.module);}
 check("exact34_project_edges",edges.length===34&&eq(edges,P.project_edges)&&eq(P.standard_roots,["Std","Lean.Elab.Command"])&&eq(P.topological_order,[...ordered]));
 const required=new Set(),visit=m=>{if(required.has(m))return;const p=byModule.get(m);if(!p)throw Error("missing copied parent "+m);required.add(m);p.imports.filter(x=>x.startsWith("P196.")).forEach(visit);};
 C.sources.forEach(t=>t.imports.filter(x=>x.startsWith("P196.")).forEach(visit));
 const projection=p=>Object.fromEntries(["module","source","object","imports"].map(k=>[k,p[k]]));
 check("selected20_retained9",required.size===20&&U.required_union===20&&U.retained_unused===9&&M.provider_policy.required_union===20&&M.provider_policy.retained_unused===9);
 check("complete_union_rows",eq(U.ordered_owners,all.map(projection))&&eq(U.required_owners,all.filter(p=>required.has(p.module)).map(projection))&&eq(U.retained_owners,all.filter(p=>!required.has(p.module)).map(projection)));
 check("closure_manifest_identity",eq(M.provider_policy.selected_source_closure,B.union.identity)&&eq(M.provider_policy.source_union,B.union.identity));
 const specs=V("TARGET_SPECS"),drivers=V("TYPED_DRIVER_SPECS"),sr=V("SOURCE_REVIEW_SPEC");
 check("exact_two_fresh",C.source_count===2&&C.sources.length===2&&specs.length===2&&M.source_selection.source_count===2);
 check("fixed_source_order",eq(C.sources.map(t=>t.source_identity.git_blob),["60196cde0cdeaf59073778fbd640aa7ed87d8b27","d9fe7a2e337605572c8ca2b1f1b6bd3e3a5ebaf0"]));
 check("full_selection_rows",eq(C.sources,S.targets));
 check("all_source_review_joins",eq(sr,M.review_evidence.source_review)&&eq(sr,C.source_review)&&eq(sr,J("sourceReview"))&&eq(sr,S.source_review));
 check("target_tuple",code.includes("TARGET_SOURCES = ("+C.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+",)"));
 const materials=[{source:B.padding_source,driver:B.padding_driver,peer:B.padding_peer},{source:B.relative_source,driver:B.relative_driver,peer:B.relative_peer}];
 for(const[i,t]of C.sources.entries()){
  const z=materials[i],n="target"+(i+1)+":",spec={module:t.module,source:t.source_identity,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names,imports:t.imports,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,type_checks:t.imported_type_check_names,full_imported_type_assertions:t.full_imported_type_assertions,diagnostic_directives:t.literal_diagnostic_directives,diagnostic_names:t.ordered_diagnostic_names,data_only:t.data_only};
  check(n+"literal_source",eq(t.source_identity,z.source.identity)&&t.full_source_utf8===z.source.text);
  check(n+"literal_driver",eq(t.imported_audit_source_identity,z.driver.identity)&&t.imported_audit_source_utf8===z.driver.text);
  check(n+"closed_exact_peer",eq(t.source_review.source,t.source_identity)&&eq(t.source_review.driver,t.imported_audit_source_identity)&&eq(t.source_review.peer,z.peer.identity)&&JSON.parse(z.peer.text).status.includes("CLOSED"));
  check(n+"full_source_loop_spec",eq(spec,specs[i]));
  check(n+"full_imported_builder_tuple",eq(drivers[t.module],{bindings:t.audit_bindings,text:z.driver.text,identity:z.driver.identity,full_type_assertions:t.full_imported_type_assertions}));
  check(n+"source_path_imports",t.relative_source===t.module.replaceAll(".","/")+".lean"&&eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports));
  check(n+"fresh_metadata",t.native_entries_at_preparation===0&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1&&t.data_only===false);
  const directives=t.full_source_utf8.split("\n").map(l=>l.trim()).filter(l=>/^#print\s+axioms\s+\S+$/.test(l)),imp=z.driver.text.split("\n").map(l=>l.trim()).filter(l=>/^#print\s+axioms\s+\S+$/.test(l));
  check(n+"grouped_no_LF_inline",eq(directives,t.literal_audit_directives)&&directives.every(l=>!l.includes("\n"))&&directives.length===t.expected_audit_count);
  check(n+"fully_qualified_imported_reports",eq(imp.map(l=>l.replace(/^#print\s+axioms\s+/,"")),t.exact_ordered_imported_audit_names)&&imp.length===t.expected_imported_audit_count);
  check(n+"public_audit_bindings",t.audit_bindings.length===t.expected_audit_count&&t.audit_bindings.every((b,j)=>b.declaration_visibility==="public"&&b.user_qualified_name===b.qualified_name&&b.qualified_name===t.exact_ordered_audit_names[j]&&b.source_directive===directives[j]&&b.imported_wrapper_qualified_name===t.exact_ordered_imported_audit_names[j]&&eq(b.literal_typed_driver,z.driver.identity)));
  check(n+"complete_type_name_vector",eq(t.imported_type_check_names,t.full_imported_type_assertions.map(a=>a.name))&&t.imported_api_bindings.length===0);
  let previous=-1;for(const[j,a]of t.full_imported_type_assertions.entries()){const at=z.driver.text.indexOf(a.command);check(n+"literal_full_type:"+j,at>previous&&a.command.startsWith(a.header+" :=")&&eq(H(a.command),a.command_identity)&&eq(H(a.header),a.header_identity));previous=at;}
  check(n+"all_driver_type_assertions",([...z.driver.text.matchAll(/^(?:example|theorem)\b/gm)]).length===t.full_imported_type_assertions.length);
  check(n+"exact_diagnostic_whitelist",eq([...t.full_source_utf8.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(m=>m[1]),t.literal_diagnostic_directives)&&t.literal_diagnostic_directives.length===0&&t.ordered_diagnostic_names.length===0);
  check(n+"source_construct_guard",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce)\b/m.test(t.full_source_utf8));
  check(n+"fresh_source_exclusions",!M.excluded_prior_source_ids.includes(t.source_identity.git_blob)&&!M.never_enter_source_ids.includes(t.source_identity.git_blob)&&!all.some(p=>p.source.git_blob===t.source_identity.git_blob));
 }
 check("vectors9_16_and7_3",eq(C.audit_vector,[7,3])&&eq(C.imported_audit_vector,[7,3])&&eq(C.imported_full_type_vector,[9,16])&&eq(M.source_selection.inline_audit_vector,[7,3])&&eq(M.source_selection.imported_full_type_vector,[9,16]));
 check("flattened_audit_order",eq(C.ordered_inline_audits,C.sources.flatMap(t=>t.exact_ordered_audit_names))&&eq(C.ordered_imported_audits,C.sources.flatMap(t=>t.exact_ordered_imported_audit_names)));
 check("zero_selected_edges",eq(C.selected_target_dependencies,[])&&eq(M.source_selection.selected_target_dependencies,[])&&eq(U.selected_target_dependencies,[])&&C.sources.every(t=>t.imports.every(m=>!C.sources.some(p=>p.module===m))));
 check("anonymous15_named10",M.source_selection.anonymous_definition_type_assertions===15&&M.source_selection.named_wrapper_type_assertions===10);
 check("original_padding_failure_held",history.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&history.invocations===1&&history.source.git_blob==="0008ae42ae60fce0a9dece3dfa03f6c7ef06cc9f"&&history.source_binding_held===true&&history.original_endpoint_status==="CLOSED_NEVER_RECALL"&&eq(history.receipt,B.padding_failure.identity)&&eq(C.sources[0].predecessor,history)&&eq(sr.original_failure,history)&&eq(M.review_evidence.original_padding_failure,B.history.identity));
 check("old_consumed_and_accepted_ids_excluded",["0008ae42ae60fce0a9dece3dfa03f6c7ef06cc9f","11f6fbdeec44c08355439b76902144ae1b8926fa","cadb9a7538955e6bcd71ab9bcd374d26ff736902"].every(x=>M.excluded_prior_source_ids.includes(x)&&M.never_enter_source_ids.includes(x)));
 check("no_continuation",M.unentered_original_admissions.length===0&&C.sources.every(t=>t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"));
 check("actual29_hydration_wait",f.hydrate_providers.text.includes("enumerate(CURRENT29_PROVIDER_SPECS, 1)")&&f.hydrate_providers.text.includes("len(PROVIDER_PINS) != 29 or len(INITIAL_PROVIDER_MODULES) != 29")&&f.await_root_bindings.text.includes("len(INITIAL_PROVIDER_MODULES) != 29"));
 check("copy_before_binding_before_entry",f.hydrate_providers.text.indexOf("validate_legacy_copy_catalog()")<f.hydrate_providers.text.indexOf("for index, provider")&&f.main.text.indexOf("hydrate_providers()")<f.main.text.indexOf("preserve_initial_context()")&&f.main.text.indexOf("preserve_initial_context()")<f.main.text.indexOf("await_root_bindings()")&&f.main.text.indexOf("await_root_bindings()")<f.main.text.indexOf("run_cohort("));
 check("original28_then_zero_original_then_physical",f.validate_legacy_copy_catalog.text.indexOf("validate_original28_copy_catalog()")<f.validate_legacy_copy_catalog.text.indexOf("validate_zero_stock_original_pass(available)")&&f.validate_legacy_copy_catalog.text.indexOf("validate_zero_stock_original_pass(available)")<f.validate_legacy_copy_catalog.text.indexOf("validate_zero_stock_physical_copy(original)")&&f.validate_legacy_copy_catalog.text.includes("ZERO_COPY_VALIDATED is not True"));
 check("actual2_source_preflight",f.preflight.text.includes("len(TARGETS) != 2 or len(TARGET_SPECS) != 2")&&f.preflight.text.includes('CATALOG["audit_vector"] != [7,3]')&&f.preflight.text.includes('CATALOG["imported_full_type_vector"] != [9,16]'));
 check("reported12plus17_copies",f.preserve_initial_context.text.includes('"accepted_providers": 12, "original_FULL_PASS_providers": 17')&&f.preflight.text.includes('"accepted": 12, "owned_PASS": 17')&&f.hydrate_providers.text.includes('"accepted": 12, "owned_actual_PASS": 17'));
 for(const n of [...new Set([...code.matchAll(/\bORIGINAL[A-Z0-9_]*_CATALOG_PIN\b/g)].map(m=>m[0]))])check("one_exact_catalog_pin_assignment:"+n,[...code.matchAll(new RegExp("^"+n+" = ","gm"))].length===1);
 for(const n of ["ZERO_PROVIDER_SPEC","ZERO_COPY_POLICY_PIN","ZERO_COPY_POLICY","ZERO_ORIGINAL_PINS","ZERO_PHYSICAL_PINS","CURRENT29_PROVIDER_SPECS","CURRENT29_COPY_AUTHORITY_PINS","ORIGINAL28_MANIFEST_PIN"])check("one_current_global_assignment:"+n,[...code.matchAll(new RegExp("^"+n+" = ","gm"))].length===1);
 const stem=M.prefix.split("/").at(-1),schema=M.root_binding_details.current_admission_schema;
 check("uploader_namespace",code.includes('PREFIX = "'+M.prefix+'"')&&code.includes('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+stem+'-" + RUN)')&&f.upload_package.text.includes('name = "'+stem+'-" + RUN + "-" + label'));
 check("workflow_namespace",B.workflow.text.includes(M.prefix+"/ACTIVATE.json")&&B.workflow.text.includes(stem+"-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}-fallback")&&B.workflow.text.includes(stem+'-" + os.environ["GITHUB_RUN_ID"]')&&B.workflow.text.includes(M.workflow_job_name));
 check("renderer_namespace_owner",B.renderer.text.includes(stem+'-"+String(run.id)')&&B.renderer.text.includes("m.owner_anchor===8308936759")&&M.owner_anchor===8308936759);
 check("operative_manifest_identities",eq(M.controller_identity,B.controller.identity)&&eq(M.source_catalog,B.catalog.identity)&&eq(M.provider_catalog,B.providers.identity)&&eq(M.root_binding_details.typed_renderer,B.renderer.identity)&&eq(M.workflow_identity,B.workflow.identity)&&eq(M.action_identity,B.action.identity)&&eq(M.launcher_identity,oldM.launcher_identity)&&eq(M.execution_budget.model,B.budget.identity));
 for(const k of ["runtime","checker","limits","allowed_axioms","preservation","root_binding_policy","global_source_entry_prefix","fresh_dependency_policy","maximum_artifacts","root_binding_wait_seconds","root_binding_max_polls","cohort_budget_seconds","job_timeout_seconds"])check("literal_limit:"+k,eq(M[k],oldM[k]));
 const budget=J("budget");
 check("finite_caps_literal",budget.per_process_seconds===1200&&budget.address_space_bytes===8589934592&&budget.threads===1&&budget.cohort_seconds===19800&&budget.job_seconds===21600&&budget.per_target_reserve_seconds===5260&&budget.final_reserve_seconds===1010&&budget.entry_cutoff_after_job_start===13530&&budget.hard_total_artifact_cap===16&&budget.maximum_modeled_total_artifacts===8);
 check("new_reads_below_same_HTTP_caps",M.read_only_route.request_hard_cap===750&&M.read_only_route.entry_request_reserve===150&&budget.additional_immutable_GET_upper_bound===17&&budget.current_conservative_GET_upper_bound===576&&M.read_only_route.conservative_ungated_GET_bound===576&&M.read_only_route.copy_blob_reads===58);
 check("unentered_preparation",M.preparation.native_processes===0&&M.preparation.source_entry_claims===0&&M.preparation.ref_mutations===0&&M.preparation.accepted_provider_compiles===0);
 const render=Function(B.renderer.text+";return renderPaddingRelativeTwoAuthority;")(),baseInput={prepared_manifest:M,manifest:JSON.parse(F.frozen_manifest_utf8),manifest_utf8:F.frozen_manifest_utf8,manifest_identity:F.frozen_manifest_identity,catalog:C,catalog_utf8:B.catalog.text,providers:P,provider_catalog_utf8:B.providers.text,run:F.run,jobs:F.jobs,probe:F.probe,context:F.context,original_successes:F.original_successes},out=render(baseInput,H);
 check("actual_renderer_exact_fixture",eq(out,F.output));
 check("31plus31_and7_fields",eq(out.files.map(x=>Object.keys(x.binding).length),[31,31])&&Object.keys(out.admission).length===7&&out.admission.entries.length===2);
 check("exact_copied_parent_plans",eq(out.files.map(x=>x.binding.direct_project_dependency_plan.map(p=>[p.kind,p.source.git_blob])),[[["COPIED_EXACT_PROVIDER","11f6fbdeec44c08355439b76902144ae1b8926fa"]],[["COPIED_EXACT_PROVIDER","7943a1ed61ec544abbcfd7c6c8d3f7c9934bb51e"]]]));
 check("fresh_global_paths",out.files.every((x,i)=>x.path===M.global_source_entry_prefix+"/"+C.sources[i].source_identity.git_blob+".json"&&x.path!==history.global_binding_path));
 const bound=Number(f.root_file_creation_authority.text.match(/if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):/)[1]),ids=C.sources.map(t=>t.source_identity.git_blob),admit=a=>!(a.length>bound||a.length!==new Set(a).size||a.some(x=>!ids.includes(x)));
 check("actual_Python_cardinality_vs_renderer",bound===2&&admit(out.admission.entries.map(x=>x.source_git_blob))&&admit(ids.slice(0,1))&&!admit([...ids,ids[0]])&&!admit([ids[0],ids[0]])&&!admit([ids[0],history.source.git_blob]));
 check("one_exact_admission_delimiter_pair",out.raw_admission.split("<!-- "+schema+" -->").length===2&&out.raw_admission.split("<!-- /"+schema+" -->").length===2&&eq(JSON.parse(out.raw_admission.split("\n").slice(1,-1).join("\n")),out.admission));
 check("synthetic_fixture_no_actions",F.synthetic===true&&F.no_external_action===true&&out.repository_mutations_performed===0&&out.native_processes_performed===0);
 const sync=x=>{x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);};
 const mutations=[
 ["third_original_success",x=>x.original_successes.push(clone(x.original_successes[0]))],
 ["wrong_owner",x=>{x.manifest.owner_anchor=8211901373;x.prepared_manifest.owner_anchor=8211901373;sync(x);}],
 ["wrong_run_attempt",x=>x.run.run_attempt=2],["string_run_id",x=>x.run.id=String(x.run.id)],
 ["wrong_job_name",x=>x.jobs.jobs[0].name+="x"],["expired_probe",x=>x.probe.expired=true],
 ["old_artifact_namespace",x=>x.probe.name=oldM.prefix.split("/").at(-1)+"-"+x.run.id+"-audit-probe"],
 ["wrong_context_head",x=>x.context.workflow_run.head_sha="a".repeat(40)],
 ["source_SHA_update_argument",x=>x.original_successes[0].arguments.sha="a".repeat(40)],
 ["wrong_source_creation_path",x=>x.original_successes[1].arguments.path+=".retry"],
 ["two_file_creation_commit",x=>x.original_successes[1].full_creation_commit.files.push(clone(x.original_successes[1].full_creation_commit.files[0]))],
 ["wrong_created_blob",x=>x.original_successes[1].full_creation_commit.files[0].sha="b".repeat(40)],
 ["coherent_wrong_source_review",x=>{x.manifest.review_evidence.source_review.rows[1].peer.git_blob="c".repeat(40);x.prepared_manifest.review_evidence.source_review=clone(x.manifest.review_evidence.source_review);sync(x);}],
 ["coherent_old28_only",x=>{x.providers.compiled_proof_providers.pop();x.providers.count=28;x.provider_catalog_utf8=JSON.stringify(x.providers,null,2)+"\n";x.manifest.provider_catalog=H(x.provider_catalog_utf8);x.prepared_manifest.provider_catalog=x.manifest.provider_catalog;sync(x);}],
 ["coherent_wrong_source_order",x=>{x.catalog.sources.reverse();x.catalog_utf8=JSON.stringify(x.catalog,null,2)+"\n";x.manifest.source_catalog=H(x.catalog_utf8);x.prepared_manifest.source_catalog=x.manifest.source_catalog;sync(x);}],
 ["numeric_admission_source_ID",x=>x.original_successes[0].source_git_blob=123]];
 for(const[name,mutate]of mutations){const x=clone(baseInput);mutate(x);let message=null;try{render(x,H);}catch(e){message=String(e.message);}if(!message)throw Error("accepted negative "+name);negatives.push({name,rejected:true,message});}
 return{schema:"P196_PADDING_RELATIVE_TWO_CURRENT29_CONTROL_CHECKS_V1",status:"EXACT_TEXT_PREDICATES_AND_JS_RENDERER_ONLY",python_executed:false,native_executed:false,total:rows.length,failed:0,rows,negative_total:negatives.length,negatives,function_inventory:{total:Object.keys(f).length,literal:Object.keys(old).length-changed.length,adapted:changed,added},typed:{binding_fields:[31,31],admission_fields:7},qualification:"Separate helper API supplies original98/physical75/8 rehashed negatives; no repeated qualification claim or original endpoint."};
}
