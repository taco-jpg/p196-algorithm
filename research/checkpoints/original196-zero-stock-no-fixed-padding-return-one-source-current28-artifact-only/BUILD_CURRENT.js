function prepareZeroStock(B,H){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const oldM=JSON.parse(B.basePrepared.text),oldC=JSON.parse(B.baseCatalog.text),P=JSON.parse(B.providers.text),A=JSON.parse(B.sourceAPI.text),Peer=JSON.parse(B.sourcePeer.text);
 const module="P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn",stem="original196-zero-stock-no-fixed-padding-return-one-source-current28-artifact-only",prefix="research/checkpoints/"+stem,claim="ORIGINAL196_ZERO_STOCK_ONE_CURRENT28_HOSTED_RESERVED",schema="FFBA_ROOT_ZERO_STOCK_ONE_CURRENT28_FIRST_ENTRY_ADMISSIONS_V1";
 const oldStem=oldM.prefix.split("/").at(-1),oldSchema=oldM.root_binding_details.current_admission_schema;
 const source=B.source,driver=B.driver,ins=A.complete_input,imp=ins.source_imports,inline=ins.inline_audit_names,imported=ins.imported_audit_names;
 if(source.identity.git_blob!==A.source.git_blob||driver.identity.git_blob!==A.driver.git_blob||Peer.source.git_blob!==source.identity.git_blob||Peer.driver.git_blob!==driver.identity.git_blob)throw Error("source peer input");
 const start=[...driver.text.matchAll(/^(example|theorem)\b/gm)].map(x=>x.index);
 if(start.length!==4)throw Error("four full types");
 const names=[module+".ZeroStock",module+".forward",...imported];
 const assertions=start.map((at,i)=>{
   const end=driver.text.indexOf("\n\n",at),command=driver.text.slice(at,end).trimEnd(),header=command.slice(0,command.indexOf(" :="));
   if(!header||command.indexOf(" :=")<0)throw Error("type delimiter");
   return {name:names[i],header,command,kind:i<2?"COMPLETE_ANONYMOUS_DEFINITION_TYPE_IN_LITERAL_DRIVER":"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER",header_identity:H(header),command_identity:H(command)};
 });
 const directives=source.text.split("\n").filter(l=>/^#print axioms /.test(l));
 const bindings=inline.map((name,i)=>({declaration_visibility:"public",user_qualified_name:name,qualified_name:name,source_directive:directives[i],type_check_command:"#check @"+name,imported_wrapper_qualified_name:imported[i],literal_typed_driver:driver.identity}));
 const reviewRow={source:source.identity,driver:driver.identity,status:"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING",peer:B.sourcePeer.identity,complete_peer_API:B.sourcePeerAPI.identity,peer_INDEX:B.sourcePeerIndex.identity,AUTHOR:A.AUTHOR,complete_source_API:B.sourceAPI.identity,source_INDEX:Peer.author_INDEX,mandatory_defining_owner_bank:A.mandatory_inherited_owner_bank,native_entries_at_preparation:0};
 const required=ins.project_DAG,all=P.accepted_pairs.concat(P.compiled_proof_providers),reqSet=new Set(required.map(p=>p.module));
 const requiredRows=all.filter(p=>reqSet.has(p.module)),retained=all.filter(p=>!reqSet.has(p.module));
 if(requiredRows.length!==19||retained.length!==9||all.length!==28)throw Error("exact 19 plus 9");
 for(const x of required){const y=requiredRows.find(p=>p.module===x.module);if(!y||JSON.stringify(y.source)!==JSON.stringify(x.source)&&y.source.git_blob!==x.source.git_blob)throw Error("required source "+x.module);if(JSON.stringify(y.imports)!==JSON.stringify(x.imports))throw Error("required imports "+x.module);}
 const scope="Central-zero persistence under original stepWord and no return among the forty-five nine-stock cap languages before contact. No all-time inverse-history cutoff, scalar-cap return exclusion, literal196 membership or safety claim.";
 const union={schema:"P196_ZERO_STOCK_CURRENT28_SELECTED_SOURCE_CLOSURE_V1",status:"EXACT_EXECUTED_COPIED_CONTEXT_UNCHANGED",provider_catalog:B.providers.identity,count:28,required_union:19,retained_unused:9,required_owners:requiredRows.map(p=>({module:p.module,source:p.source,object:p.object,imports:p.imports})),retained_owners:retained.map(p=>({module:p.module,source:p.source,object:p.object,imports:p.imports})),direct_selected_imports:imp.filter(p=>p.startsWith("P196.")),accepted_provider_compiles:0};
 const review={status:"ZERO_STOCK_ONE_CURRENT28_DISTINCT_SOURCE_API_REVIEW_CLOSED_NATIVE_PENDING",selected_source_ids:[source.identity.git_blob],rows:[reviewRow],parent_qualification:{...clone(oldM.review_evidence.source_review.parent_qualification),same_run:"No selected dependency edges. The sole project import is the exact accepted copied QuietGapCompleteCaps0692.",selected_required_union:19,retained_unused:9},original_owners_preserved:true,scope};
 const target={module,relative_source:module.replaceAll(".","/")+".lean",source_identity:source.identity,full_source_utf8:source.text,imports:imp,exact_ordered_audit_names:inline,exact_ordered_imported_audit_names:imported,expected_audit_count:2,expected_imported_audit_count:2,audit_bindings:bindings,literal_audit_directives:directives,imported_api_bindings:[],imported_type_check_names:names,imported_audit_source_utf8:driver.text,imported_audit_source_identity:driver.identity,audit_template_qualification:"LITERAL_REVIEWED_TWO_ANONYMOUS_DEFINITION_ASSERTIONS_TWO_NAMED_FULL_TYPES_AND_TWO_FULLY_QUALIFIED_AUDITS",verification_scope:"FRESH_REVIEWED_ORIGINAL_STEPWORD_ZERO_STOCK_NO_RETURN_BEFORE_CONTACT",proof_claim:A.complete_author.mathematical_result.return_obstruction,predecessor:null,original_catalog_sequence:null,full_topological_sequence:1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",data_only:false,full_imported_type_assertions:assertions,literal_diagnostic_directives:[],ordered_diagnostic_names:[],source_review:reviewRow};
 const catalog={schema:oldC.schema,status:"ONE_PEER_CLOSED_SOURCE_NATIVE_PENDING",source_count:1,sources:[target],copied_context_count:28,actual_selected_required_union:19,retained_unused_providers:9,total_union_after_all_selected_PASS:29,audit_vector:[2],imported_audit_vector:[2],imported_full_type_vector:[4],ordered_inline_audits:inline,ordered_imported_audits:imported,selected_target_dependencies:[],source_review:review,p196_impossibility_claims:0,qualification:scope};
 const spec={module,source:source.identity,audits:inline,imported_audits:imported,imports:imp,verification_scope:target.verification_scope,proof_claim:target.proof_claim,predecessor:null,type_checks:names,full_imported_type_assertions:assertions,diagnostic_directives:[],diagnostic_names:[],data_only:false};
 const driverSpecs={[module]:{bindings,text:driver.text,identity:driver.identity,full_type_assertions:assertions}};
 let c=B.baseController.text;const spans=[];
 function replace(before,after,label){if(before===after)return;const n=c.split(before).length-1;if(n!==1)throw Error("unique "+label+":"+n);const offset=c.indexOf(before);c=c.slice(0,offset)+after+c.slice(offset+before.length);spans.push({label,offset,before,after});}
 function line(key,after){const matches=c.split("\n").filter(l=>l.startsWith(key+" = "));if(matches.length!==1)throw Error("line "+key);replace(matches[0],key+" = "+after,key);}
 const json=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";
 replace('"""Four exact inverse/profile sources over twenty-eight accepted copied providers.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nOriginal32 qualification is preserved; only the selected28 source/object pairs are installed.\n"""','"""One exact zero-stock source over twenty-eight accepted copied providers.\nInert preparation; Root alone freezes, activates and creates the original source binding.\nThe source needs nineteen copied owners; nine additional accepted copies remain literal.\n"""',"module description");
 line("PREFIX",JSON.stringify(prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(stem+"-")+' + RUN)');
 line("CLAIM_MARKER",JSON.stringify(claim));line("TARGET_SOURCES",'("'+source.identity.git_blob+'",)');
 const excluded=[...oldM.excluded_prior_source_ids];for(const p of oldC.sources)if(!excluded.includes(p.source_identity.git_blob))excluded.push(p.source_identity.git_blob);
 line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(JSON.stringify).join(", ")+")");
 line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+schema+" -->"));line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+schema+" -->"));
 line("TARGET_SPECS",json([spec]));line("TYPED_DRIVER_SPECS",json(driverSpecs));line("SOURCE_REVIEW_SPEC",json(review));
 const fn=n=>{const at=c.indexOf("\ndef "+n+"(");if(at<0)throw Error("fn "+n);return c.slice(at+1).split(/\n(?=\S)/)[0];};
 const amend=(name,repls)=>{const old=fn(name);let next=old;for(const [a,b]of repls){if(!next.includes(a))throw Error(name+" missing "+a);next=next.split(a).join(b);}replace(old,next,"function:"+name);};
 amend("preflight",[
 ["FOUR_FRESH_EVEN_ZERO_COMPLETE_RAW_SOURCES_EXACT_CURRENT28_NO_REPLAY","ONE_FRESH_ZERO_STOCK_SOURCE_EXACT_CURRENT28_NO_REPLAY"],
 ["Exact four-source distinct review map is still required","Exact singleton distinct review map is still required"],
 ["Exact four reviewed inverse and raw-profile source catalog","Exact reviewed zero-stock singleton source catalog"],
 ["len(TARGETS) != 4 or len(TARGET_SPECS) != 4","len(TARGETS) != 1 or len(TARGET_SPECS) != 1"],
 ["Exactly the four peer-closed family sources are selected","Exactly the peer-closed zero-stock singleton is selected"],
 ['CATALOG["audit_vector"] != [4, 3, 5, 5]','CATALOG["audit_vector"] != [2]'],
 ['CATALOG["imported_full_type_vector"] != [4, 3, 5, 5]','CATALOG["imported_full_type_vector"] != [4]'],
 ['CATALOG["imported_audit_vector"] != [4, 3, 5, 5]','CATALOG["imported_audit_vector"] != [2]'],
 ["Exact two-edge inverse/profile dependency/type/audit vectors differ","Exact zero-edge singleton dependency/type/audit vectors differ"],
 ['"targets": 4, "inline_audits": 17, "imported_audits": 17','"targets": 1, "inline_audits": 2, "imported_audits": 2'],
 ['"imported_full_type_assertions": 17','"imported_full_type_assertions": 4']]);
 amend("root_file_creation_authority",[[oldSchema,schema],["len(ids) > 4","len(ids) > 1"]]);
 amend("upload_package",[[oldStem+"-",stem+"-"]]);
 amend("main",[["ORIGINAL_FOUR_FRESH_EVEN_ZERO_COMPLETE_RAW_SOURCE_CHECK","ORIGINAL_ONE_FRESH_ZERO_STOCK_SOURCE_CHECK"]]);
 amend("validate_legacy_copy_catalog",[['or M["provider_policy"]["required_union"] != 28','or M["provider_policy"]["required_union"] != 19\n            or M["provider_policy"]["retained_unused"] != 9']]);
 let inv=c;for(const x of [...spans].reverse()){if(inv.slice(x.offset,x.offset+x.after.length)!==x.after)throw Error("inverse offset");inv=inv.slice(0,x.offset)+x.before+inv.slice(x.offset+x.after.length);}if(inv!==B.baseController.text)throw Error("inverse");
 const controller={text:c,identity:H(c)};
 const delta={schema:"P196_ZERO_STOCK_ONE_CURRENT28_CONTROLLER_DELTA_V1",status:"INERT_UNEXECUTED",baseline:B.baseController.identity,current:controller.identity,offset_units:"JavaScript UTF16 code units",offset_basis:"SEQUENTIAL_CURRENT_TEXT",spans,forward_and_reverse_exact:true,scope:"Current singleton source data, live namespace/admission and exact selected required19/retained9 count only. All native/network/copied-proof guard bodies otherwise literal."};
 let renderer=B.baseRenderer.text;
 const repl=(a,b)=>{if(!renderer.includes(a))throw Error("renderer missing "+a);renderer=renderer.split(a).join(b);};
 repl("renderEvenZeroCompleteRawFourAuthority","renderZeroStockOneAuthority");repl(oldStem,stem);repl(oldSchema,schema);
 repl("catalog.sources.length===4","catalog.sources.length===1");repl("Inverse/profile four-source/twenty-eight-copy cardinality differs","Zero-stock one-source/twenty-eight-copy cardinality differs");
 const oldOrder=renderer.match(/ const ordered=(\[[^\n]+\]);/)[1];repl(oldOrder,JSON.stringify([source.identity.git_blob]));
 const oldReview=renderer.match(/ const exactSourceReview=([^\n]+);/)[1];repl(oldReview,JSON.stringify(review));
 repl("Exact four-source distinct review map is required","Exact singleton distinct review map is required");
 repl("input.original_successes.length===4","input.original_successes.length===1");
 repl("Exactly four supported original create-file successes required","Exactly one supported original create-file success required");
 let wf=B.baseWorkflow.text.split(oldStem).join(stem).split(oldM.workflow_job_name).join("Original196 zero-stock no-fixed-padding-return one current28 artifact-only");
 wf=wf.replace("four-sources-once:","one-source-once:").replace("Wait for four exact Root bindings then verify family sources once","Wait for the exact Root binding then verify the zero-stock source once");
 const action="name: Original196 zero-stock one current28 artifact-only\ndescription: One fresh zero-stock source; four full imported types and two audits over twenty-eight accepted copies.\nruns:\n  using: node24\n  main: entry.js\n";
 const budget={schema:"P196_ZERO_STOCK_ONE_CURRENT28_BUDGET_V1",source_count:1,copied_provider_count:28,required_copied_count:19,retained_unused_count:9,source_entry_cap:1,native_processes_maximum:3,per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_seconds:19800,job_seconds:21600,transport_seconds:600,upload_kill_allowance_seconds:110,per_target_reserve_seconds:5260,final_reserve_seconds:1010,entry_cutoff_after_job_start:13530,GET_hard_cap:750,GET_entry_reserve:150,inherited_GET_upper_bound:559,maximum_modeled_controller_artifacts:5,maximum_modeled_total_artifacts:6,hard_controller_artifact_cap:15,hard_total_artifact_cap:16,qualification:"All executed native/time/network/upload limits and finite admission reserve remain literal. One target has compile, same-object official checker and full imported driver; no completion guarantee."};
 const outputs={controller,delta:{text:J(delta),identity:H(J(delta))},catalog:{text:J(catalog),identity:H(J(catalog))},union:{text:J(union),identity:H(J(union))},renderer:{text:renderer,identity:H(renderer)},workflow:{text:wf,identity:H(wf)},action:{text:action,identity:H(action)},budget:{text:J(budget),identity:H(J(budget))},sourceReview:{text:J(review),identity:H(J(review))}};
 const M=clone(oldM);M.status="PREPARED_AWAITING_DISTINCT_CONTROL_REVIEW_AND_ROOT_FREEZE";M.prefix=prefix;M.claim_marker=claim;M.workflow_path=".github/workflows/"+stem+".yml";M.workflow_job_name="Original196 zero-stock no-fixed-padding-return one current28 artifact-only";
 M.controller_identity=controller.identity;M.workflow_identity=outputs.workflow.identity;M.action_identity=outputs.action.identity;M.source_catalog=outputs.catalog.identity;M.provider_catalog=B.providers.identity;
 M.excluded_prior_source_ids=excluded;M.never_enter_source_ids=[...new Set([...M.never_enter_source_ids,...oldC.sources.map(t=>t.source_identity.git_blob)])];
 M.prior_source_current_disposition="ONE_FRESH_ZERO_STOCK_SOURCE_EXACT_CURRENT28_NO_REPLAY";
 M.source_selection={schema:"P196_ZERO_STOCK_ONE_FRESH_CURRENT28_SOURCE_SELECTION_V1",source_count:1,source_order:[{module,source:source.identity}],inline_audit_vector:[2],imported_audit_vector:[2],imported_full_type_vector:[4],anonymous_definition_type_assertions:2,named_wrapper_type_assertions:2,source_diagnostic_vector:[0],selected_target_dependencies:[],native_entries_at_preparation:0,data_only_targets:[],required_copied_union:19,retained_unused_providers:9,scope,drivers:[{module,identity:driver.identity,types:names,inline_audits:inline,imported_audits:imported}]};
 M.provider_policy.required_union=19;M.provider_policy.retained_unused=9;M.provider_policy.full_union_after_all_selected_PASS=29;M.provider_policy.selected_source_closure=outputs.union.identity;M.provider_policy.qualification="Exact executed28 source/object/import rows are copied. This selected source needs19; nine additional copies remain unchanged. Complete historical original32 and cap original/physical gates remain literal.";
 M.artifact_accounting={probe:1,initial_context_metadata:1,per_entered_target_compile:1,per_entered_target_final_result:1,all1_target_artifacts:2,cohort_final:1,maximum_modeled_controller_artifacts:5,separate_workflow_fallback:1,maximum_modeled_total_artifacts:6,maximum_controller_artifacts:15,maximum_including_fallback:16,overwrite:false,denial_stops_fallback:true};
 M.execution_budget={model:outputs.budget.identity,bounded:true,maximum_native_processes:3,source_count:1,stages_per_entered_target:3,maximum_target_reserve_seconds:5260,final_reserve_seconds:1010,entry_cutoff_after_actual_job_start:13530,qualification:budget.qualification};
 M.root_binding_details={...M.root_binding_details,source_binding_count:1,current_admission_schema:schema,admission_delimiters:["<!-- "+schema+" -->","<!-- /"+schema+" -->"],creation:"Root supported create_file without SHA for one fresh exact global path, after actual run/probe and exact28-copy hydration. Complete supported success/readback and sole-added commit required.",stage_witness:"The sole project import is copied accepted QuietGapCompleteCaps0692. No selected fresh dependency or continuation.",typed_renderer:outputs.renderer.identity};
 M.activation_policy.sole_added_activation_file=prefix+"/ACTIVATE.json";
 M.review_evidence.source_review=review;M.review_evidence.exact_delta=outputs.delta.identity;M.review_evidence.current_distinct_control_review=null;delete M.review_evidence.Root_freeze_review;
 M.review_evidence.prior_executed_control_basis={controller:B.baseController.identity,prepared_manifest:B.basePrepared.identity,frozen_manifest:B.baseM.identity,provider_catalog:B.providers.identity,Root_control:oldM.review_evidence.current_distinct_control_review||{git_blob:"fce1d53b6f952708b8fa1cf8bf0b2a21af2a0e50"},complete_API:{git_blob:"45249d7b3ca953152d9e956e3e6174ed9666546d"},INDEX:B.baseIndex.identity,mandatory_route:{git_blob:"3af76be10ec6e05bebc28fdebacff8e90944519d"}};
 M.review_evidence.author_checks="Exact source-loop/driver/selected-count/namespace/admission predicates, reversible controller delta, unchanged copied qualification bodies and typed synthetic authority; Python/native unexecuted.";
 M.review_evidence.qualification="Whole source peer closed. Distinct singleton control review and Root freeze remain required.";
 M.preparation={...M.preparation,source_text_readbacks:1,source_status:review.status,qualification:"Immutable UTF8 evidence and inert preparation only. Existing28 copied records are unchanged; selected source required19/retained9. No payload, native, source claim or ref mutation."};
 outputs.manifest={text:J(M),identity:H(J(M))};
 return outputs;
}