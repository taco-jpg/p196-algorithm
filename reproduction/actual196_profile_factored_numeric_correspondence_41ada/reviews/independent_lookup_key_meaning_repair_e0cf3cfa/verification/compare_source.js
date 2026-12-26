"use strict";
return function compareSourcePacket(I,H) {
 const checks=[]; const derived={}; const groups={}; let group="identity";
 const canonical=x=>JSON.stringify(H.canonical(x));
 const summarize=x=>{const s=canonical(x);return s!==undefined&&s.length>800?{serialized_identity:H.identity(s),summary:"Full value retained in pinned raw input."}:x;};
 const eq=(label,actual,expected)=>{const pass=canonical(actual)===canonical(expected);const entry={group,label,pass,actual:summarize(actual),expected:summarize(expected)};checks.push(entry);if(I.onCheck)I.onCheck(entry);return pass;};
 const yes=(label,v)=>eq(label,!!v,true);
 const raw=k=>{if(typeof I.raw[k]!=="string")throw Error("Missing pinned text "+k);return I.raw[k];};
 const J=k=>JSON.parse(raw(k));
 const sj=f=>J("subject/"+f);
 const id=k=>H.identity(raw(k));
 const pin=(label,actual,expected)=>{for(const k of ["git_blob","sha256","bytes"])eq(label+"."+k,actual[k],expected[k]);};
 const counts=(s,part)=>{if(!part)throw Error("Empty literal replacement refused");return s.split(part).length-1;};
 const source=raw("source"),old=raw("subject/reference/failed_source.lean.txt");
 const request=J("request"),manifest=J("manifest"),tree=J("scoped_tree"),commit=J("commit_metadata"),authorReadback=J("author_readback");
 const R=request.required_review_fields,scope=I.scope;
 for(const [key,expected] of Object.entries(I.input_identities))pin("raw."+key,id(key),expected);
 eq("subject_commit",commit.sha,scope.commit);eq("single_parent",commit.parents.map(p=>p.sha),[scope.parent]);eq("root_tree",commit.tree.sha,scope.root_tree);
 eq("owned_tree",tree.sha,scope.owned_tree);eq("owned_tree_not_truncated",tree.truncated,false);
 const blobs=tree.tree.filter(x=>x.type==="blob"),byPath=new Map(blobs.map(x=>[x.path,x]));
 const declared=[...manifest.files,{path:"review_request.json",...id("request")},{path:"source_manifest.json",...id("manifest")}];
 eq("manifest_listed_count",manifest.listed_file_count,manifest.files.length);eq("manifest_total_count",manifest.total_packet_files,declared.length);
 eq("total_subject_paths",blobs.length,149);eq("manifest_path_set",[...byPath.keys()].sort(),declared.map(x=>x.path).sort());
 eq("unique_manifest_paths",new Set(declared.map(x=>x.path)).size,declared.length);
 for(const d of declared){const t=byPath.get(d.path);yes("path_present."+d.path,t);if(t){eq("path_git."+d.path,t.sha,d.git_blob);eq("path_bytes."+d.path,t.size,d.bytes);eq("path_mode."+d.path,t.mode,"100644");}}
 for(const [a,b] of [["source","commit_path_source"],["request","commit_path_request"],["manifest","commit_path_manifest"]])eq("commit_bound_raw."+a,raw(a),raw(b));
 for(const [field,key] of Object.entries({source:"source",source_record:"subject/source_record.json",source_manifest:"manifest",source_derivation:"subject/source_derivation.json",dependency_inventory:"subject/dependency_inventory.json",endpoint_plan:"subject/endpoint_plan.json",declaration_progress_contract:"subject/declaration_progress_contract.json",api_binding:"subject/api_binding.json"}))pin("request."+field,request[field],id(key));
 eq("author_readback_commit",authorReadback.source_commit,scope.commit);eq("author_readback_root",authorReadback.source_root_tree,scope.root_tree);eq("author_readback_owned",authorReadback.source_owned_tree,scope.owned_tree);
 eq("author_readback_path_count",authorReadback.path_identity_count,149);
 for(const row of authorReadback.path_identities){const t=byPath.get(row.path);yes("readback_path_present."+row.path,t);if(t){eq("readback_identity."+row.path,[row.sha,row.size],[t.sha,t.size]);}eq("readback_pass."+row.path,row.pass,true);}
 group="retained_history";
 const pm=sj("history/resource_repair2_source/source_manifest.json");
 const oldRows=[...pm.files,{path:"source_manifest.json",...id("subject/history/resource_repair2_source/source_manifest.json")}];
 eq("historical_count",oldRows.length,108);eq("recorded_history_count",manifest.history_files,108);
 for(const row of oldRows){const t=byPath.get("history/resource_repair2_source/"+row.path);yes("historical_path."+row.path,t);if(t){eq("historical_git."+row.path,t.sha,row.git_blob);eq("historical_bytes."+row.path,t.size,row.bytes);}}
 const prior=sj("reference/prior_source_API_review.json");
 eq("prior_source_review_subject",prior.reviewed_commit,"fe5e1cc403ff9be66eab83b5e9c81eb3c647241f");
 pin("previous_source",id("subject/reference/failed_source.lean.txt"),{git_blob:prior.source_git_blob,sha256:prior.source_sha256,bytes:prior.source_bytes});
 eq("prior_review_is_source_only",prior.source_only,true);eq("prior_review_not_elaboration",prior.target_elaboration_verified,false);
 group="exact_delta";
 const d=sj("source_derivation.json");
 pin("derivation_input",id("subject/reference/failed_source.lean.txt"),d.input);pin("derivation_output",id("source"),d.output);
 eq("operation_count",d.operations.length,2);eq("recorded_operation_count",d.operation_count,2);
 let forward=old,total=0;
 for(const [i,op] of d.operations.entries()){yes("nonempty_from."+i,op.from.length>0);eq("forward_occurrences."+i,counts(forward,op.from),op.count);eq("one_occurrence."+i,op.count,1);forward=forward.split(op.from).join(op.to);total+=op.count;}
 eq("complete_forward_bytes",forward,source);eq("substitution_count",total,2);eq("recorded_substitutions",d.substitution_count,2);
 let inverse=source;
 for(const [i,op] of [...d.operations].reverse().entries()){yes("nonempty_to."+i,op.to.length>0);eq("inverse_occurrences."+i,counts(inverse,op.to),op.count);inverse=inverse.split(op.to).join(op.from);}
 eq("complete_inverse_bytes",inverse,old);
 eq("helper_insertion_anchor",d.operations[0].from,'factored_decl_progress "00_before_Key"\n');
 yes("route_delta_only",d.operations[1].from.startsWith("  | route target letter a b =>\n")&&d.operations[1].to.startsWith("  | route target letter a b =>\n"));
 const marker=s=>[...s.matchAll(/^factored_decl_progress "([^"]+)"\n/gm)].map(m=>({label:m[1],offset:m.index,length:m[0].length}));
 const sm=marker(source),om=marker(old);
 eq("marker_labels_unchanged",sm.map(x=>x.label),om.map(x=>x.label));eq("marker_count",sm.length,24);
 eq("source_after_marker04",source.slice(sm[4].offset),old.slice(om[4].offset));
 const names=["Key","lookupKey","Meaning","lookup_key_meaning","nativeKey","AgreesWithExisting","existing_numeric_keys_bound","signedLiteral","signedClause","InterpretsClause","negative_literal_iff","bool_false_iff","interpreted_literal_iff","signed_clause_iff","Row","Row.valid","Row.clause","implication_clause","implication2_clause","reverse_clause","valid_row_holds","same_witness_factored_numeric_rows"];
 const declaration=(s,ms,i)=>{const body=s.slice(ms[i].offset+ms[i].length,ms[i+1].offset);const m=/^(?:private )?(?:inductive|def|theorem) [A-Za-z0-9_.]+/m.exec(body);if(!m)throw Error("Missing literal declaration "+i);return body.slice(m.index).trimEnd()+"\n";};
 const declaredMap=sj("unchanged_declarations.json");eq("existing_declaration_order",declaredMap.declarations.map(x=>x.name),names);
 let same=0;
 for(let i=0;i<names.length;i++){const a=declaration(old,om,i),b=declaration(source,sm,i),row=declaredMap.declarations[i];pin("declaration_original."+names[i],H.identity(a),row.original);pin("declaration_current."+names[i],H.identity(b),row.current);eq("declaration_changed_only_route."+names[i],a===b,names[i]!=="lookup_key_meaning");eq("declaration_recorded_same."+names[i],row.unchanged,a===b);if(a===b)same++;}
 eq("unchanged_existing_count",same,21);
 const newDecls=[...source.matchAll(/^(private )?(inductive|def|theorem) ([A-Za-z0-9_.]+)/gm)].map(x=>[x[1]||"",x[2],x[3]]);
 const oldDecls=[...old.matchAll(/^(private )?(inductive|def|theorem) ([A-Za-z0-9_.]+)/gm)].map(x=>[x[1]||"",x[2],x[3]]);
 eq("existing_declaration_list",newDecls.slice(1),oldDecls);eq("single_added_private_theorem",newDecls[0],["private ","theorem","singleton_pair_alias_meaning"]);eq("total_mathematical_declarations",newDecls.length,23);
 const statements=sj("unchanged_endpoint_statements.json"),ep=sj("endpoint_plan.json"),oldEp=sj("reference/original_endpoint_plan.json");
 eq("four_public_statement_records",statements.statements.length,4);
 const statement=(s,name)=>{const start=s.indexOf("theorem "+name+" ");if(start<0)throw Error("Missing statement");const end=s.indexOf(" := by",start);if(end<0)throw Error("Missing statement delimiter");return s.slice(start,end).trim();};
 for(const row of statements.statements){const a=statement(old,row.name),b=statement(source,row.name);eq("public_statement_raw."+row.name,a,b);eq("recorded_statement."+row.name,b,row.statement);pin("statement_pin."+row.name,H.identity(b),row.pin);pin("old_statement_pin."+row.name,H.identity(a),row.original_pin);}
 eq("endpoint_order",ep.endpoints,oldEp.endpoints);eq("qualified_endpoint_order",ep.qualified_endpoints,R.ordered_endpoints);
 const prints=[...source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]);
 eq("four_prints",prints.length,4);eq("print_order",prints,ep.endpoints.map(x=>x.slice(ep.namespace.length+1)));
 eq("no_added_imports",[...source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),[...old.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]));
 yes("no_placeholder_proofs",!/\b(sorry|admit|sorryAx)\b/.test(source));yes("no_new_axiom_command",!/^axiom\s/m.test(source));
 group="exact_API";
 const api=sj("api_binding.json"),table=raw("subject/reference/IncomingProfileQuotientTable.lean.txt"),quotient=raw("subject/reference/IncomingProfileQuotient.lean.txt");
 const route=api.retained_APIs[0];pin("actual_route_api_source",id("subject/reference/IncomingProfileQuotientTable.lean.txt"),route.source);
 yes("route_namespace",table.includes("namespace Agent104.DFASafety.NativeVendor.IncomingProfile.Quotient.Table\n"));
 eq("route_api_statement",statement(table,"route_singleton_eq"),route.statement);
 yes("route_singleton_proof_interface",table.includes(route.statement+" := by\n  rw [← collectedRoute_iff]\n  simp [collectedRoute, h]\n"));
 yes("rep_alias_unfolding",table.includes("abbrev rep := Agent104.DFASafety.NativeVendor.IncomingProfile.Table.rep\n"));
 yes("target_applications_type",table.includes("def targetApplications (target : Nat × Nat) : List (List Nat × Nat) :="));
 yes("route_meaning_definition",quotient.includes("def routesFromZ {N : Nat} (rep : Nat → Nat)\n    (z : List Nat → Nat → Fin N → Fin N → Prop)\n    (target letter : Nat) (a p' : Fin N) : Prop :=\n  ∃ out, Triple rep target letter out ∧\n    z (qSourceSet rep target letter out) out a p'"));
 const helper=source.slice(source.indexOf("private theorem singleton_pair_alias_meaning"),sm[0].offset).trimEnd()+"\n";
 yes("helper_table_free",!helper.includes("IncomingProfile"));yes("helper_abstract_list",helper.includes("(entries : List (α × β))"));yes("helper_callback_exact",helper.includes("(single : ∀ x y, entries = [(x, y)] →\n      meaning (pick x y) ↔ meaning fallback)"));
 yes("helper_empty_case",helper.includes("| nil => exact Iff.rfl"));yes("helper_pair_case",helper.includes("| mk x y => exact single x y rfl"));yes("helper_long_case",helper.includes("| cons next rest => exact Iff.rfl"));
 yes("route_callback_is_accepted_API",d.operations[1].to.includes("(IncomingProfile.Quotient.Table.route_singleton_eq\n            z target letter out sources h a b).symm"));
 yes("route_no_new_premise",statement(source,"lookup_key_meaning")===statement(old,"lookup_key_meaning"));
 group="dependencies";
 const inv=sj("dependency_inventory.json"),oldInv=sj("reference/original_dependency_inventory.json"),mods=new Map(inv.modules.map(x=>[x.module,x]));
 eq("current_imports",inv.modules.length,87);eq("unique_imports",mods.size,87);eq("target_closure",inv.prospective_total_module_closure,88);
 eq("all_87_rows_unchanged",inv.modules,oldInv.modules);eq("direct_imports_match_Lean",inv.direct_imports,[...source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]));eq("direct_import_alias",inv.direct_p196_imports,inv.direct_imports);
 eq("new_inventory_source",[inv.source_sha256,inv.source_bytes],[id("source").sha256,id("source").bytes]);eq("old_inventory_source",[oldInv.source_sha256,oldInv.source_bytes],[id("subject/reference/failed_source.lean.txt").sha256,id("subject/reference/failed_source.lean.txt").bytes]);
 eq("target_not_imported",mods.has(inv.module),false);eq("missing_object_carriers",inv.missing_original_object_carriers,[]);
 for(const [i,row] of inv.modules.entries()){eq("unchanged_import_row."+row.module,row,oldInv.modules[i]);yes("source_digest."+row.module,/^[0-9a-f]{64}$/.test(row.source_sha256));yes("object_digest."+row.module,/^[0-9a-f]{64}$/.test(row.object_sha256));yes("source_size."+row.module,Number.isSafeInteger(row.source_bytes)&&row.source_bytes>0);yes("object_size."+row.module,Number.isSafeInteger(row.object_bytes)&&row.object_bytes>0);for(const dep of row.direct_p196_imports||[])yes("closure_edge."+row.module+"->"+dep,mods.has(dep));}
 for(const basename of ["IncomingProfileQuotient","IncomingProfileQuotientTable"]){const row=mods.get("P196.FoldedDFAMonitor.NativeEncodingCompleteness."+basename);const actual=id("subject/reference/"+basename+".lean.txt");pin("accepted_API_import."+basename,actual,{sha256:row.source_sha256,bytes:row.source_bytes,git_blob:row.source_git_blob});}
 group="progress_and_limits";
 const progress=sj("declaration_progress_contract.json"),oldProgress=sj("reference/original_declaration_progress_contract.json"),limits=sj("resource_limits.json").limits;
 eq("markers_contract_unchanged",progress.markers,oldProgress.markers);eq("marker_labels_contract",sm.map(x=>x.label),progress.markers.map(x=>x.label));eq("progress_bytes",H.utf8(sm.map(x=>"P196_FACTORED_DECL "+x.label+"\n").join("")).length,1062);
 eq("progress_before_first_decl",source.indexOf("private theorem singleton_pair_alias_meaning")<sm[0].offset,true);eq("same_progress_command",source.slice(source.indexOf('elab "factored_decl_progress'),source.indexOf("/-- Eliminate only an abstract list.")),old.slice(old.indexOf('elab "factored_decl_progress'),om[0].offset));
 const opts=s=>[...s.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]);
 eq("all_source_options",opts(source),opts(old));
 eq("limits",limits,{wall_seconds:60,address_space_bytes:8589934592,jobs:1,stack_kib:262144,max_rec_depth:10000,max_heartbeats:4000000,warning_as_error:true,limits_increased:false});
 group="failed_original_binding";
 const fail=sj("original_failure_binding.json"),root=sj("original_failure/root_failure_verification.json"),receipt=sj("original_failure/compiler_stage_receipt.json"),custody=sj("original_failure/custody_manifest.json"),log=raw("subject/original_failure/compiler_stage_log.log");
 for(const [field,expected] of Object.entries({source_commit:"ccd6336d3aeb240628bbe9edb7f3fea645843108",run_id:51970067249,job_id:160682694701,attempt:1})){eq("root_origin."+field,root[field],expected);eq("custody_origin."+field,custody[field],expected);}
 eq("failure_binding_source",fail.actual_source_commit,root.source_commit);eq("failure_binding_run",[fail.run_id,fail.job_id,fail.attempt],[root.run_id,root.job_id,root.attempt]);
 pin("failure_root_pin",id("subject/original_failure/root_failure_verification.json"),fail.root_failure_verification);pin("failure_receipt_pin",id("subject/original_failure/compiler_stage_receipt.json"),fail.compile_receipt);pin("failure_log_pin",id("subject/original_failure/compiler_stage_log.log"),fail.compiler_log);
 eq("original_failure_source",receipt.source_sha256,id("subject/reference/failed_source.lean.txt").sha256);eq("failure_timeout",receipt.status,"TIMEOUT");eq("failure_returncode",receipt.returncode,null);eq("failure_seconds",receipt.wall_seconds,60.06405660600001);eq("receipt_timeout_limit",receipt.timeout_seconds,60);eq("receipt_memory_limit",receipt.virtual_memory_limit_bytes,8589934592);
 eq("receipt_command_modes",receipt.command.slice(1,4),["-j1","-s262144","-DwarningAsError=true"]);eq("receipt_prior_inputs_count",Object.keys(receipt.protected_inputs_before).length,2379);eq("receipt_preserved_inputs",receipt.protected_inputs_before,receipt.protected_inputs_after);
 eq("log_markers",log.split("\n").filter(x=>x.startsWith("P196_FACTORED_DECL ")),om.slice(0,4).map(x=>"P196_FACTORED_DECL "+x.label));yes("bad_alloc_present",log.includes("std::bad_alloc"));eq("marker04_absent",log.includes("P196_FACTORED_DECL 04_"),false);
 eq("original_intake_closed",[root.original_log_requests,root.decoder_invocations,root.original_intake_closed,root.original_artifact_reads],[1,1,true,0]);eq("custody_intake_closed",[custody.original_intake.original_log_requests,custody.original_intake.decoder_invocations,custody.original_intake.original_intake_closed,custody.original_intake.original_artifact_reads],[1,1,true,0]);eq("failure_binding_intake",[fail.original_intake.original_log_requests,fail.original_intake.decoder_invocations,fail.original_intake.closed,fail.original_intake.artifact.read],[1,1,true,false]);
 eq("failed_result_no_acceptance",[root.object_exported,root.compiled_report_exported,root.full_kernel_acceptance,root.accepted_endpoints],[false,false,false,0]);
 for(const [field,path] of [["compiler_log_sha256","subject/original_failure/compiler_stage_log.log"],["compile_receipt_sha256","subject/original_failure/compiler_stage_receipt.json"]])eq("root_pin."+field,root[field],id(path).sha256);
 for(const name of ["compiler_stage_receipt","compiler_stage_log"]){const file=custody.files.find(x=>x.role===name);yes("raw_custody_role."+name,file);if(file){const key=name==="compiler_stage_receipt"?"subject/original_failure/compiler_stage_receipt.json":"subject/original_failure/compiler_stage_log.log";pin("custody."+name,id(key),file);}}
 group="required_consumer_fields";
 Object.assign(derived,{
 status:"PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR_SOURCE_API",repair_index:3,lookup_key_meaning_repair_index:1,module:ep.module,module_count:1,endpoint_count:4,ordered_endpoints:ep.endpoints,
 source_sha256:id("source").sha256,source_git_blob:id("source").git_blob,source_bytes:id("source").bytes,previous_source_sha256:id("subject/reference/failed_source.lean.txt").sha256,previous_source_bytes:id("subject/reference/failed_source.lean.txt").bytes,
 accepted_dependencies:inv.modules.length,target_closure:inv.modules.length+1,accepted_dependency_modules:inv.modules.length,prospective_total_module_closure:inv.modules.length+1,
 dependency_inventory_sha256:id("subject/dependency_inventory.json").sha256,endpoint_plan_sha256:id("subject/endpoint_plan.json").sha256,source_derivation_sha256:id("subject/source_derivation.json").sha256,declaration_progress_contract_sha256:id("subject/declaration_progress_contract.json").sha256,source_manifest_sha256:id("manifest").sha256,
 all_endpoint_statements_unchanged:true,mathematical_definitions_unchanged:true,original_87_import_rows_unchanged:true,later_source_from_marker04_byte_identical:true,unchanged_existing_declarations:same,added_private_theorems:1,exact_operations:d.operations.length,exact_substitutions:total,forward_exact:forward===source,inverse_exact:inverse===old,
 observed_failure_source_commit:root.source_commit,observed_failure_run_id:root.run_id,observed_failure_job_id:root.job_id,observed_failure_custody_commit:root.custody_commit,
 original_failure_verification_sha256:id("subject/original_failure/root_failure_verification.json").sha256,original_failure_receipt_sha256:id("subject/original_failure/compiler_stage_receipt.json").sha256,original_failure_log_sha256:id("subject/original_failure/compiler_stage_log.log").sha256,
 original_intake_closed:true,original_log_requests:1,original_decoder_invocations:1,original_artifact_reads:0,exact_internal_failure_operation_known:false,resource_improvement_observed:false,progress_markers:sm.length,maximum_raw_progress_bytes:1062,resource_limits_unchanged:true,limits,same_witness_preserved:true,actual_numeric_interpretation_remains_required:true,source_only:true,target_elaboration_verified:false,execution_authorized:false,subject_calls:0,target_compiler_calls:0,accepted_import_compiles:0,old_proof_replays:0,original_intake_calls:0,decoder_calls:0,runtime_calls:0,fixture_calls:0,ref_mutations:0
 });
 eq("required_field_count",Object.keys(R).length,62);eq("exact_required_fields",Object.keys(derived).sort(),Object.keys(R).sort());
 for(const [key,expected]of Object.entries(R))eq("consumer."+key,derived[key],expected);
 const record=sj("source_record.json");
 for(const k of ["actual_source_API_review","actual_new_compile_receipt","actual_new_object","actual_official_acceptance"])eq("new_actual_null."+k,record[k],null);
 eq("source_elaboration_unobserved",record.source_elaboration_observed,false);eq("resource_improvement_unobserved",record.resource_improvement_observed,false);
 eq("full_CNF_not_claimed",record.complete_current_CNF_correspondence_claimed,false);eq("native_enablement_not_claimed",record.native_enablement_claimed,false);
 eq("P196_unresolved",record.P196,"UNRESOLVED");
 for(const c of checks){if(!groups[c.group])groups[c.group]={checks:0,passed:0};groups[c.group].checks++;if(c.pass)groups[c.group].passed++;}
 return {schema:"p196-independent-factored-lookup-source-comparisons-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_TEXT_AND_METADATA_ONLY":"FAIL_SOURCE_TEXT_OR_METADATA",subject:scope,checks:checks.length,passed:checks.filter(c=>c.pass).length,groups,comparisons:checks,derived_consumer_fields:derived,source_execution:0,old_validator_calls:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0};
};
