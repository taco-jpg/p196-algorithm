function prepareZeroPaddingTwo(B,H,pythonFunctionSpans){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),oldM=JSON.parse(B.base_manifest.text),oldC=JSON.parse(B.base_catalog.text);
 const S=JSON.parse(B.selection.text),targets=clone(S.targets),review=clone(S.source_review),history=clone(S.original_failure);
 if(targets.length!==2||targets[0].source_identity.git_blob!=="11f6fbdeec44c08355439b76902144ae1b8926fa"||targets[0].module!=="P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn")throw Error("fixed fresh TWO source selection");
 if(!targets[1].imports.includes(targets[0].module)||targets.some(t=>t.native_entries_at_preparation!==0||t.entry_kind!=="FRESH_ORIGINAL_FIRST_COMPILATION"))throw Error("fresh SAME-run parent policy");
 const stem="original196-zero-stock-padding-repair-two-source-current28-artifact-only",prefix="research/checkpoints/"+stem,claim="ORIGINAL196_ZERO_STOCK_PADDING_REPAIR_TWO_CURRENT28_HOSTED_RESERVED",schema="FFBA_ROOT_ZERO_STOCK_PADDING_REPAIR_TWO_CURRENT28_FIRST_ENTRY_ADMISSIONS_V1";
 const oldStem=oldM.prefix.split("/").at(-1),oldSchema=oldM.root_binding_details.current_admission_schema,oldName=oldM.workflow_job_name,newName="Original196 zero-stock padding repair two current28 artifact-only";
 const inline=targets.map(t=>t.exact_ordered_audit_names.length),imported=targets.map(t=>t.exact_ordered_imported_audit_names.length),types=targets.map(t=>t.full_imported_type_assertions.length),diagnostics=targets.map(t=>t.literal_diagnostic_directives.length);
 const edges=[{consumer_index:2,provider_index:1,module:targets[0].module,source:targets[0].source_identity,required_status:"REQUIRE_FULL_PASS"}];
 const specs=targets.map(t=>({module:t.module,source:t.source_identity,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names,imports:t.imports,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,type_checks:t.imported_type_check_names,full_imported_type_assertions:t.full_imported_type_assertions,diagnostic_directives:t.literal_diagnostic_directives,diagnostic_names:t.ordered_diagnostic_names,data_only:false}));
 const driverSpecs=Object.fromEntries(targets.map(t=>[t.module,{bindings:t.audit_bindings,text:t.imported_audit_source_utf8,identity:t.imported_audit_source_identity,full_type_assertions:t.full_imported_type_assertions}]));
 const catalog={...clone(oldC),status:"TWO_PEER_CLOSED_FRESH_SOURCES_NATIVE_PENDING",source_count:2,sources:targets,total_union_after_all_selected_PASS:30,audit_vector:inline,imported_audit_vector:imported,imported_full_type_vector:types,ordered_inline_audits:targets.flatMap(t=>t.exact_ordered_audit_names),ordered_imported_audits:targets.flatMap(t=>t.exact_ordered_imported_audit_names),selected_target_dependencies:edges,source_review:review,qualification:S.scope};
 const excluded=[...new Set([...oldM.excluded_prior_source_ids,...oldC.sources.map(t=>t.source_identity.git_blob)])];
 let c=B.base_controller.text;const spans=[];
 const replace=(before,after,label)=>{if(before===after)return;if(c.split(before).length!==2)throw Error("unique "+label);const offset=c.indexOf(before);c=c.slice(0,offset)+after+c.slice(offset+before.length);spans.push({label,offset,before,after});};
 const line=(name,value)=>{const m=c.match(new RegExp("^"+name+" = .*$","m"));if(!m)throw Error("constant "+name);replace(m[0],name+" = "+value,name);};
 const json=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";

 replace('"""One exact zero-stock source over twenty-eight accepted copied providers.\nInert preparation; Root alone freezes, activates and creates the original source binding.\nThe source needs nineteen copied owners; nine additional accepted copies remain literal.\n"""','"""Two exact zero-stock and padding sources over twenty-eight accepted copied providers.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nThe consumer requires the same-run repaired supplier to pass all three native gates.\n"""',"module description");
 line("PREFIX",JSON.stringify(prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(stem+"-")+' + RUN)');
 line("CLAIM_MARKER",JSON.stringify(claim));line("TARGET_SOURCES","("+targets.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+",)");
 line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(JSON.stringify).join(", ")+")");
 line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+schema+" -->"));line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+schema+" -->"));
 line("TARGET_SPECS",json(specs));line("TYPED_DRIVER_SPECS",json(driverSpecs));line("SOURCE_REVIEW_SPEC",json(review));
 const amend=(name,repls)=>{const old=pythonFunctionSpans(c)[name].text;let next=old;for(const [a,b]of repls){if(!next.includes(a))throw Error(name+" missing "+a);next=next.split(a).join(b);}replace(old,next,"function:"+name);};
 amend("preflight",[
 ["ONE_FRESH_ZERO_STOCK_SOURCE_EXACT_CURRENT28_NO_REPLAY","TWO_FRESH_ZERO_STOCK_PADDING_SOURCES_EXACT_CURRENT28_NO_REPLAY"],
 ["Exact singleton distinct review map is still required","Exact two-source distinct review map is still required"],
 ["Exact reviewed zero-stock singleton source catalog","Exact reviewed zero-stock and padding source catalog"],
 ["len(TARGETS) != 1 or len(TARGET_SPECS) != 1","len(TARGETS) != 2 or len(TARGET_SPECS) != 2"],
 ["Exactly the peer-closed zero-stock singleton is selected","Exactly the two peer-closed zero-stock and padding sources are selected"],
 ['CATALOG["audit_vector"] != [2]','CATALOG["audit_vector"] != '+JSON.stringify(inline)],
 ['CATALOG["imported_full_type_vector"] != [4]','CATALOG["imported_full_type_vector"] != '+JSON.stringify(types)],
 ['CATALOG["imported_audit_vector"] != [2]','CATALOG["imported_audit_vector"] != '+JSON.stringify(imported)],
 ["Exact zero-edge singleton dependency/type/audit vectors differ","Exact one-edge two-source dependency/type/audit vectors differ"],
 ['"targets": 1, "inline_audits": 2, "imported_audits": 2','"targets": 2, "inline_audits": '+inline.reduce((a,b)=>a+b,0)+', "imported_audits": '+imported.reduce((a,b)=>a+b,0)],
 ['"imported_full_type_assertions": 4','"imported_full_type_assertions": '+types.reduce((a,b)=>a+b,0)],
 ['"source_diagnostic_lines": 0','"source_diagnostic_lines": '+diagnostics.reduce((a,b)=>a+b,0)]]);
 amend("root_file_creation_authority",[[oldSchema,schema],["len(ids) > 1","len(ids) > 2"]]);
 amend("upload_package",[[oldStem+"-",stem+"-"]]);
 amend("main",[["ORIGINAL_ONE_FRESH_ZERO_STOCK_SOURCE_CHECK","ORIGINAL_TWO_FRESH_ZERO_STOCK_PADDING_SOURCE_CHECK"]]);
 let inv=c;for(const x of [...spans].reverse()){if(inv.slice(x.offset,x.offset+x.after.length)!==x.after)throw Error("inverse offset");inv=inv.slice(0,x.offset)+x.before+inv.slice(x.offset+x.after.length);}if(inv!==B.base_controller.text)throw Error("inverse");
 const controller={text:c,identity:H(c)};
 const delta={schema:"P196_ZERO_STOCK_PADDING_TWO_CURRENT28_CONTROLLER_DELTA_V1",baseline:B.base_controller.identity,current:controller.identity,offset_units:"JavaScript UTF16 code units",offset_basis:"SEQUENTIAL_CURRENT_TEXT",spans,forward_and_reverse_exact:true,scope:"Fresh repaired supplier and new padding consumer, one SAME-run dependency, live namespace and admission count only. All copied-provider, native, network, resource and parent-resolution guard bodies remain literal."};
 let renderer=B.base_renderer.text;
 const repl=(a,b)=>{if(!renderer.includes(a))throw Error("renderer missing "+a);renderer=renderer.split(a).join(b);};
 repl("renderZeroStockOneAuthority","renderZeroPaddingTwoAuthority");repl(oldStem,stem);repl(oldSchema,schema);
 repl("catalog.sources.length===1","catalog.sources.length===2");repl("Zero-stock one-source/twenty-eight-copy cardinality differs","Zero-stock padding two-source/twenty-eight-copy cardinality differs");
 repl(renderer.match(/ const ordered=(\[[^\n]+\]);/)[1],JSON.stringify(targets.map(t=>t.source_identity.git_blob)));
 repl(renderer.match(/ const exactSourceReview=([^\n]+);/)[1],JSON.stringify(review));
 repl("Exact singleton distinct review map is required","Exact two-source distinct review map is required");
 repl("input.original_successes.length===1","input.original_successes.length===2");repl("Exactly one supported original create-file success required","Exactly two supported original create-file successes required");

 let wf=B.base_workflow.text.split(oldStem).join(stem).split(oldName).join(newName);
 wf=wf.replace("one-source-once:","two-sources-once:").replace("Wait for the exact Root binding then verify the zero-stock source once","Wait for two exact Root bindings then verify the repaired supplier and padding consumer once");
 const action="name: Original196 zero-stock padding two current28 artifact-only\ndescription: Fresh repaired zero-stock supplier and padding consumer; thirteen full types and nine audits over twenty-eight accepted copies.\nruns:\n  using: node24\n  main: entry.js\n";
 const budget={...JSON.parse(B.base_budget.text),schema:"P196_ZERO_STOCK_PADDING_TWO_CURRENT28_BUDGET_V1",source_count:2,source_entry_cap:2,native_processes_maximum:6,maximum_modeled_controller_artifacts:7,maximum_modeled_total_artifacts:8,qualification:"All executed native/time/network/upload limits and finite admission reserve remain literal. Each of two targets has compile, same-object official checker and exact imported driver. One SAME-run edge; no completion guarantee. The inherited four-target GET bound still covers this two-target selection."};
 const union={...JSON.parse(B.base_union.text),schema:"P196_ZERO_STOCK_PADDING_CURRENT28_CLOSURE_V1",selected_sources:targets.map(t=>({module:t.module,source:t.source_identity,imports:t.imports})),direct_selected_imports:targets.map(t=>({module:t.module,project_imports:t.imports.filter(x=>x.startsWith("P196."))})),selected_target_dependencies:edges,inherited_required_and_retained_rows:B.base_union.identity};
 const outputs={controller,delta:{text:J(delta),identity:H(J(delta))},catalog:{text:J(catalog),identity:H(J(catalog))},renderer:{text:renderer,identity:H(renderer)},workflow:{text:wf,identity:H(wf)},action:{text:action,identity:H(action)},budget:{text:J(budget),identity:H(J(budget))},union:{text:J(union),identity:H(J(union))},sourceReview:{text:J(review),identity:H(J(review))},history:{text:J(history),identity:H(J(history))}};
 const M=clone(oldM);
 M.status="PREPARED_AWAITING_DISTINCT_CONTROL_REVIEW_AND_ROOT_FREEZE";M.prefix=prefix;M.claim_marker=claim;M.workflow_path=".github/workflows/"+stem+".yml";M.workflow_job_name=newName;
 M.controller_identity=controller.identity;M.action_identity=outputs.action.identity;M.workflow_identity=outputs.workflow.identity;M.source_catalog=outputs.catalog.identity;
 M.excluded_prior_source_ids=excluded;M.never_enter_source_ids=[...new Set([...M.never_enter_source_ids,...oldC.sources.map(t=>t.source_identity.git_blob)])];
 M.prior_source_current_disposition="TWO_FRESH_ZERO_STOCK_PADDING_SOURCES_EXACT_CURRENT28_NO_REPLAY";
 M.source_selection={schema:"P196_ZERO_STOCK_PADDING_TWO_FRESH_CURRENT28_SOURCE_SELECTION_V1",source_count:2,source_order:targets.map(t=>({module:t.module,source:t.source_identity})),inline_audit_vector:inline,imported_audit_vector:imported,imported_full_type_vector:types,anonymous_definition_type_assertions:4,named_wrapper_type_assertions:9,source_diagnostic_vector:diagnostics,selected_target_dependencies:edges,native_entries_at_preparation:0,data_only_targets:[],required_copied_union:19,retained_unused_providers:9,scope:S.scope,drivers:targets.map(t=>({module:t.module,identity:t.imported_audit_source_identity,types:t.imported_type_check_names,inline_audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names}))};
 M.provider_policy.full_union_after_all_selected_PASS=30;M.provider_policy.selected_source_closure=outputs.union.identity;
 M.provider_policy.qualification="The exact executed28 source/object/import rows are copied unchanged. Both selected sources share nineteen required copied owners and nine retained copies. Target two additionally requires SAME-run target-one FULL PASS; no ZeroStock object is treated as an initial copy.";
 M.artifact_accounting={probe:1,initial_context_metadata:1,per_entered_target_compile:1,per_entered_target_final_result:1,all2_target_artifacts:4,cohort_final:1,maximum_modeled_controller_artifacts:7,separate_workflow_fallback:1,maximum_modeled_total_artifacts:8,maximum_controller_artifacts:15,maximum_including_fallback:16,overwrite:false,denial_stops_fallback:true};
 M.execution_budget={...M.execution_budget,model:outputs.budget.identity,maximum_native_processes:6,source_count:2,qualification:budget.qualification};
 M.root_binding_details={...M.root_binding_details,source_binding_count:2,current_admission_schema:schema,admission_delimiters:["<!-- "+schema+" -->","<!-- /"+schema+" -->"],creation:"Root supported create_file without SHA for each of two fresh exact global paths, after actual run/probe and exact28-copy hydration. Complete supported success/readback and sole-added commit required for each.",stage_witness:"Target one imports accepted copied QuietGapCompleteCaps0692. Target two imports the repaired ZeroStock module and requires its SAME-run compile, same-object kernel, exact imported driver, original receipt and both preserved artifacts before local entry.",typed_renderer:outputs.renderer.identity};
 M.activation_policy.sole_added_activation_file=prefix+"/ACTIVATE.json";
 M.review_evidence.source_review=review;M.review_evidence.exact_delta=outputs.delta.identity;M.review_evidence.current_distinct_control_review=null;delete M.review_evidence.Root_freeze_review;
 M.review_evidence.prior_executed_control_basis={controller:B.base_controller.identity,prepared_manifest:B.base_manifest.identity,frozen_manifest:B.base_frozen.identity,Root_control:B.base_control.identity,provider_catalog:M.provider_catalog,complete_API:{git_blob:"5a5cf7e35d676ab4312ab6a3cdd0d643854fc744"},INDEX:{git_blob:"a2279c44075cf812c42f7ca22572c61f5afa4cb5"},mandatory_route:{git_blob:"4032700f0a8640aaac7366264c57a27a1db18389"}};
 M.review_evidence.original_zero_stock_failure=outputs.history.identity;
 M.review_evidence.author_checks="Exact two-source loop and imported drivers, literal provider/process/resolver guards, namespace/admission count, reversible delta and typed synthetic authority; Python and native unexecuted.";
 M.review_evidence.qualification="Both exact source/API peers must be closed. Distinct current control review and Root freeze are required before activation.";
 M.preparation={...M.preparation,source_text_readbacks:2,source_status:review.status,qualification:"Immutable UTF8 evidence and inert preparation only. Original failed cadb source remains held/excluded. Exact28 copied records unchanged, selected required19/retained9. Two fresh sources, one SAME-run dependency. No payload, native, source claim or ref mutation."};
 outputs.manifest={text:J(M),identity:H(J(M))};return outputs;
}
