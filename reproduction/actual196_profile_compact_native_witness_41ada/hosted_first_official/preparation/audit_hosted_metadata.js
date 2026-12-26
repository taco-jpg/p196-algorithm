function(I,H){
 const groups={};let checks=0;
 const need=(group,ok)=>{checks++;groups[group]=(groups[group]||0)+1;if(!ok)throw Error("Metadata check "+group+" #"+checks);};
 const canonical=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const J=k=>JSON.parse(I.raw[k]),root="/workspace/scratch/41adaf5a294f",D=root+"/profile_compact_native_witness/compile_repair_0001",G=D+"/official_gate";
 const req=J("requirements"),old=J("original_requirements"),plan=J("hosted_plan"),strict=J("expected_plan"),cr=J("strict_receipt"),inv=J("inventory"),ep=J("endpoint"),inputs=J("execution_inputs"),original=J("strict_report"),primary=J("strict_primary");
 const byPath=new Map(req.destinations.map(r=>[r.path,r]));
 need("requirements_scope",req.required_paths===3633&&req.distinct_payloads===1881&&req.accepted_dependencies===90&&req.target_closure===91);
 need("requirements_unique",byPath.size===3633&&Object.keys(req.contents).length===1881);
 for(const row of req.destinations){
  need("destination_canonical",row.path.startsWith(root+"/")&&!row.path.includes("/../")&&!row.path.includes("//")&&Number.isSafeInteger(row.bytes)&&row.bytes>=0);
  const item=req.contents[row.content_key];need("destination_payload",!!item&&row.sha256===row.content_key&&item.sha256===row.sha256&&row.bytes===item.bytes);
 }
 for(const row of old.destinations)need("2849_original_paths_unchanged",eq(byPath.get(row.path),row));
 for(const[key,row]of Object.entries(old.contents))need("1600_original_locators_unchanged",eq(req.contents[key],row));
 need("old_scope",old.destinations.length===2849&&Object.keys(old.contents).length===1600);
 need("compile_maps",eq(cr.protected_inputs_before,cr.protected_inputs_after)&&Object.keys(cr.protected_inputs_before).length===2850);
 for(const[path,sha]of Object.entries(cr.protected_inputs_before)){
  need("2850_original_compile_map",byPath.get(path)?.sha256===sha);
  const pin=strict.files[path.slice(root.length+1)];need("2850_strict_protection",pin?.sha256===sha&&pin.bytes===byPath.get(path).bytes);
 }
 for(const row of inputs.protected_files)need("original_input_descriptors",byPath.get(row.path)?.sha256===row.sha256&&byPath.get(row.path)?.bytes===row.bytes);
 need("runtime_isolation",req.new_runtime_destination===D+"/hosted_official_runtime"&&!req.destinations.some(r=>r.path===req.new_runtime_destination||r.path.startsWith(req.new_runtime_destination+"/")));
 need("original_READY",req.original_runtime_ready.path===D+"/hosted_runtime/NATIVE_RUNTIME_READY.json"&&req.original_runtime_ready.sha256==="061897abb010a9d730623d1cf4f1883c5aa8791a092dcf602702dfdcc830f0e4"&&req.original_runtime_ready.bytes===4063);
 need("original_READY_map",eq({sha256:byPath.get(req.original_runtime_ready.path).sha256,bytes:byPath.get(req.original_runtime_ready.path).bytes},{sha256:req.original_runtime_ready.sha256,bytes:4063}));
 const inventories=[["395_phase",I.phase_files,D+"/original_hosted_compile_source/"],["56_math_source",I.source_files,D+"/prepared_source/"],["274_freezer",I.freezer_files,G+"/"]];
 for(const[name,rows,prefix]of inventories)for(const r of rows)need(name,byPath.get(prefix+r.path)?.sha256===r.sha256&&byPath.get(prefix+r.path)?.bytes===r.bytes);
 need("inventory_cardinalities",I.phase_files.length===395&&I.source_files.length===56&&I.freezer_files.length===274);
 need("parent_inventory",eq(J("parent_inventory").files,I.phase_files)&&J("parent_inventory").commit===plan.compile_preparation_commit&&J("parent_inventory").prefix===plan.parent_source_prefix);
 const bodies=J("custody_manifest").raw_bodies;need("20_original_bodies",bodies.length===20);
 for(const r of bodies){const leaf=r.repository_path.split("/").pop();need("raw_custody_alias",byPath.get(D+"/original_compile_evidence/raw/"+leaf)?.sha256===r.sha256&&byPath.get(D+"/original_compile_evidence/raw/"+leaf)?.bytes===r.bytes);}
 need("closed_original_intake",J("custody_manifest").intake_closed===true&&J("custody_manifest").original_log_acquisitions===1&&J("custody_manifest").original_decoder_invocations===1&&J("custody_manifest").original_artifact.unread===true);
 need("same_strict_object",strict.modules[0].object_sha256===cr.object_sha256&&cr.object_sha256===plan.object_sha256&&plan.object_bytes===181376&&cr.object_bytes===181376);
 need("same_strict_source",plan.source_sha256===cr.source_sha256&&plan.source_sha256===ep.source_sha256&&ep.source_bytes===4137&&plan.source_bytes===4137);
 need("same_original_receipt",H(I.raw.strict_receipt).sha256===plan.compile_receipt_sha256&&strict.modules[0].compile_receipt_sha256===plan.compile_receipt_sha256);
 need("same_original_report",H(I.raw.strict_report).sha256===plan.compiled_report_sha256&&original.compile_receipt_sha256===plan.compile_receipt_sha256&&original.object_sha256===plan.object_sha256);
 need("source_graph_scope",inv.modules.length===90&&inv.accepted_dependency_modules===90&&inv.prospective_total_module_closure===91&&inv.module===plan.module);
 const names=new Map(inv.modules.map(r=>[r.module,r]));need("unique_graph",names.size===90);
 const direct=["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage","P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator"];
 need("direct_imports",eq(inv.direct_imports,direct)&&eq(ep.direct_imports,direct));
 const reached=new Set(),todo=[...direct];while(todo.length){const name=todo.pop();if(reached.has(name))continue;need("graph_member",names.has(name));reached.add(name);todo.push(...names.get(name).direct_p196_imports);}
 need("complete_graph",reached.size===90&&!reached.has(plan.module));
 const complete={};for(const r of inv.modules){complete[r.module]={source:r.source_sha256,object:r.object_sha256};for(const [p,h,b]of [[r.source,r.source_sha256,r.source_bytes],[r.object,r.object_sha256,r.object_bytes]])need("180_import_pair_pins",byPath.get(root+"/"+p)?.sha256===h&&byPath.get(root+"/"+p)?.bytes===b);}
 need("accepted_pin_map",eq(strict.accepted_module_pins,complete));complete[plan.module]={source:plan.source_sha256,object:plan.object_sha256};
 need("91_exact_closure",eq(strict.closures.ProfileCompactNativeWitness,complete)&&eq(original.complete_closure,complete));
 need("one_qualified_endpoint",ep.endpoints.length===1&&eq(plan.endpoints,ep.qualified_endpoints)&&eq(strict.modules[0].endpoints,ep.endpoints));
 need("strict_file_count",Object.keys(strict.files).length===3546&&plan.official_plan_files===3546);
 for(const[p,r]of Object.entries(strict.files))need("all_strict_locators",byPath.get(root+"/"+p)?.sha256===r.sha256&&byPath.get(root+"/"+p)?.bytes===r.bytes);
 const full=Object.fromEntries(Object.entries(strict.files).map(([p,r])=>[p,r.sha256]));
 for(const r of inv.modules){full[root+"/"+r.source]=r.source_sha256;full[root+"/"+r.object]=r.object_sha256;}
 need("3726_full_keys",Object.keys(full).length===3726&&eq(full,I.full_protections)&&plan.actual_official_expected_protection_entries===3726);
 const sourcePins={requirements_sha256:"requirements",workflow_sha256:"workflow",restorer_sha256:"restorer",official_plan_sha256:"expected_plan",wrapper_sha256:"expected_wrapper",parent_source_inventory_sha256:"parent_inventory",freezer_source_review_sha256:"freezer_peer",freezer_sha256:"freezer",diagnostic_printer_sha256:"producer",execution_inputs_sha256:"execution_inputs",inventory_sha256:"inventory",endpoint_plan_sha256:"endpoint"};
 for(const[field,raw]of Object.entries(sourcePins))need("named_file_digest",plan[field]===H(I.raw[raw]).sha256);
 need("coordinator_PLAN_SHA",I.raw.coordinator.includes("PLAN_SHA = '"+H(I.raw.hosted_plan).sha256+"'"));
 need("restorer_REQUIREMENTS_SHA",I.raw.restorer.includes("REQUIREMENTS_SHA = '"+H(I.raw.requirements).sha256+"'"));
 for(const[name,pin]of [["DOWNLOADER_SHA",plan.artifact_downloader_sha256],["RUNTIME_RESTORER_SHA",plan.runtime_restorer_sha256]])need("restorer_helper_constant",I.raw.restorer.includes(name+" = '"+pin+"'"));
 for(const src of [I.raw.coordinator,I.raw.restorer])need("READY_literal",src.includes(req.original_runtime_ready.sha256)&&src.includes(", 4063)"));
 const peer=J("freezer_peer");need("actual_freezer_gate",peer.status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_ACTUAL_FREEZER_SOURCE"&&peer.reviewed_commit===plan.freezer_source_commit&&peer.freezer_sha256===plan.freezer_sha256&&peer.compile_receipt_sha256===plan.compile_receipt_sha256&&peer.proof_calls===0);
 need("actual_scope_gate",J("scope_peer").status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE"&&H(I.raw.scope_peer).sha256===plan.scope_template_review_sha256);
 need("actual_strict_gate",J("strict_peer").status==="PASS_PROFILE_COMPACT_NATIVE_WITNESS_ORIGINAL_STRICT_COMPILATION_REVIEW"&&H(I.raw.strict_peer).sha256===plan.independent_actual_strict_review_sha256);
 need("failure_history",eq(plan.previous_failed_compile,primary.previous_failed_compile)&&eq(strict.previous_failed_compile,primary.previous_failed_compile)&&plan.same_failed_source_retried===false&&req.original_native_witness_artifact_reopened===false);
 need("actual_fields_still_null",["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt"].every(k=>plan[k]===null));
 need("resource_limits",plan.per_stage_timeout_seconds===1200&&plan.official_wrapper_outer_timeout_seconds===2460&&plan.restoration_timeout_seconds===1800&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1);
 need("proof_budget",plan.official_wrapper_invocation_limit===1&&plan.source_recompiles===0&&plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.native_queries===0&&plan.solver_calls===0);
 need("single_bound_wrapper",I.raw.template.split("__ACTUAL_PLAN_SHA__").length===2&&I.raw.template.replace("__ACTUAL_PLAN_SHA__",plan.official_plan_sha256)===I.raw.expected_wrapper);
 need("workflow_single_coordinator",I.raw.workflow.split('python3 -B -E "$PACKAGE/run_first_official.py" --package "$PACKAGE"').length===2&&I.raw.workflow.includes("if: always()")&&I.raw.workflow.includes("actions/upload-artifact@v4"));
 need("producer_exact",plan.diagnostic_printer_sha256==="12093b37c6b70546521fc4189cd416ce7859dfd385ec039ef02d1c14a32b435c"&&plan.diagnostic_max_file_bytes===4194304&&plan.diagnostic_max_total_bytes===16777216&&plan.diagnostic_chunk_bytes===3072);
 const known={plan:{...plan,_package:plan.package},inputs,inventory:inv,parent_inventory:J("parent_inventory"),frozen:strict,requirements:req,original};
 let literalReads=0;for(const[name,value]of Object.entries(known)){const pattern=new RegExp("\\b"+name+"\\['([^']+)'\\]","g");for(const m of I.raw.coordinator.matchAll(pattern)){literalReads++;need("existing_JSON_literal_fields",Object.prototype.hasOwnProperty.call(value,m[1]));}}
 const futureKeys={invocation:Object.keys(J("reference_invocation")),official:Object.keys(J("reference_official")),freeze:["status","plan_sha256","wrapper_sha256","object_sha256","compile_receipt_sha256","compiler_calls","checker_calls","old_proof_replays"],restored:["status","requirements_sha256","p196_compilations","p196_replays","original_protected_paths","actual_compile_protected_paths","compiled_target_restored_without_recompile","restored_files"],manifest:["schema","files"],dispatch:["independent_review_sha256","schema","mode","expected_parent"],review:["reviewed_commit","status","module","accepted_dependencies","protected_paths","original_protected_paths","source_recompiles","hosted_status","old_import_compiles","old_proof_replays"]};
 let futureReads=0;for(const[name,fields]of Object.entries(futureKeys)){const pattern=new RegExp("\\b"+name+"\\['([^']+)'\\]","g");for(const m of I.raw.coordinator.matchAll(pattern)){futureReads++;need("future_field_contract_only",fields.includes(m[1]));}}
 need("no_actual_claim_from_shapes",plan.source_derived_expected_plan_not_actual_freeze===true&&plan.original_compile_archive_downloaded===false);
 return{schema:"p196-native-witness-hosted-official-source-metadata-audit-v1",status:"PASS_SOURCE_ONLY_HOSTED_BINDINGS",checks,groups,existing_JSON_literal_reads:literalReads,future_JSON_field_contract_reads:futureReads,requirements_paths:3633,payloads:1881,strict_files:3546,full_keys:3726,accepted_imports:90,closure_modules:91,actual_future_receipts_evaluated:false,subject_calls:0,freezer_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_intake_calls:0};
}