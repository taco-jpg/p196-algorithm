function verifyAliasRepair48Gate(I,H) {
 const f=I.files,rows=I.rows.slice().sort((a,b)=>a.path.localeCompare(b.path)),by=new Map(rows.map(r=>[r.path,r])),checks=[];
 const eq=(a,b)=>H.canon(a)===H.canon(b),j=p=>JSON.parse(f[p]),fp=H.fingerprint;
 const check=(id,pass)=>checks.push({id,pass:!!pass});
 const rowEq=(a,b)=>!!a&&!!b&&a.mode===b.mode&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const p=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),recipe=j("ALIAS_DATA_INPUT_RECIPE.json");
 const prior=j("prior/alias_failed_f4/gate_pins.json"),priorReview=j("prior/alias_failed_f4/INDEPENDENT_CONTROL_REVIEW.json");
 const baseline=j("ACTUAL_F4_BASELINE_ROWS.json"),preserve=j("ACTUAL_F4_BASELINE_PRESERVATION.json");
 const ctrl=f["run_gate.py"],workflow=f["WORKFLOW.yml"],oldCtrl=f["prior/alias_failed_f4/run_gate.py"],oldWorkflow=f["prior/alias_failed_f4/WORKFLOW.yml"];
 const scope={accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check("unique_complete_current_rows",by.size===rows.length&&rows.length===req.current_file_count);
 check("exact_current_pin_path_set",eq(Object.keys(p.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
 check("self_pin_excluded",!("gate_pins.json" in p.files));
 check("exact_current_counts",req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 check("disabled_current_schema",p.enabled===false&&p.schema==="p196-r64-eight18-alias-repair-native-v1"&&p.activation_blockers.length>0);
 check("unchanged_scope_and_limits",eq(p.new_scope,scope)&&eq(p.limits,limits)&&eq(prior.new_scope,scope)&&eq(prior.limits,limits));
 check("fresh_exact_route",p.proposed_branch==="research/f86-eight18-alias-repair-native-20261225"&&p.proposed_workflow===".github/workflows/research-f86-eight18-alias-repair-native-20261225.yml");
 check("two_key_pending_review_descriptor",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 check("no_forged_current_controls",j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW"&&j("INDEPENDENT_CONTROL_REVIEW.json").approved===false);
 for(const r of rows){
   check("current_row:"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256)&&!r.path.split("/").includes("..")&&!r.path.includes("TRANSFER_PRIVATE"));
   check("pin:"+r.path,r.path==="gate_pins.json"?rowEq(r,fp(f[r.path])):p.files[r.path]===r.sha256);
 }
 check("exact_whole_text_recipe",eq(recipe.whole_text_paths,["gate_pins.json",...Object.keys(f).sort().filter(x=>x!=="gate_pins.json")])&&recipe.whole_text_count===Object.keys(f).length);
 for(const path of recipe.whole_text_paths)check("whole_text:"+path,typeof f[path]==="string"&&rowEq(by.get(path),fp(f[path])));
 check("exact_actual_baseline_tree",baseline.commit==="7261e928086e9134b7f68ca1412bbea743b64c4b"&&baseline.rows.length===2824&&H.buildGitTree(baseline.rows,H).sha==="0cfc15eea26453d1d7e75b51c803b4e65de948d9");
 check("exact_failed_baseline_pins",fp(f["prior/alias_failed_f4/gate_pins.json"]).sha256==="dcfca3ac81a87094c61e91cb22b49f89103b3796a0c5ab69c9a29021fe4d072a"&&prior.enabled===true&&prior.native_task_fence===4);
 check("genuine_prior_full_controls",fp(f["prior/alias_failed_f4/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="ee58d413e23bec7ad50527c3eb47d7fc4f79913195c4a5956f70208ac2bded72"&&priorReview.candidate.commit==="d4e9f6e93a3b504acc4a2858faa5f21bd08464d2"&&priorReview.status==="PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(priorReview.approved_scope,scope)&&eq(priorReview.approved_limits,limits));
 check("complete_prior_immutable_approval",eq(priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(prior.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 check("prior_workflow_and_closure_approval",priorReview.approved_workflow_sha256===prior.files["WORKFLOW.yml"]&&eq(priorReview.approved_operative_closure,prior.closure)&&priorReview.approved_input_handoff_sha256===prior.files["ACCEPTED48_HANDOFF.json"]);
 check("complete2824_preservation",preserve.baseline_file_count===2824&&preserve.files.length===2824&&new Set(preserve.files.map(x=>x.original_path)).size===2824&&new Set(preserve.files.map(x=>x.current_path)).size===2824);
 const oldMap=new Map(baseline.rows.map(r=>[r.path,r]));
 for(const r of preserve.files){const old=oldMap.get(r.original_path),cur=by.get(r.current_path);check("preserve_original:"+r.original_path,rowEq(r,old)&&rowEq(cur,old)&&(r.current_path===r.original_path||r.current_path==="prior/alias_failed_f4/"+r.original_path)&&r.sha256===(r.original_path==="gate_pins.json"?fp(f["prior/alias_failed_f4/gate_pins.json"]).sha256:prior.files[r.original_path]));}
 const metadata=j("ALIAS_METADATA_DELTA.json"),changed=rows.filter(r=>oldMap.has(r.path)&&!rowEq(r,oldMap.get(r.path))).map(r=>r.path).sort(),added=rows.filter(r=>!oldMap.has(r.path)).map(r=>r.path);
 check("exact_complete_path_delta",eq(metadata.modified_paths,changed)&&eq(metadata.added_paths,added)&&metadata.deleted_paths.length===0&&metadata.all_originals_recoverable===true);
 for(const prefix of ["original46/","current_repair/","source_chain/","prior/five_actual/"]){const old=baseline.rows.filter(r=>r.path.startsWith(prefix));for(const r of old)check("unchanged_historical:"+r.path,rowEq(by.get(r.path),r));}
 const manifestExclusions=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
 const bound=rows.filter(r=>!manifestExclusions.includes(r.path));
 check("exact_body_manifest",eq(j("BODY_BINDINGS.json").files,bound)&&eq(j("BODY_BINDINGS.json").exclusions,manifestExclusions));
 check("exact_source_manifest",eq(j("SOURCE_MANIFEST.json").files,bound)&&eq(j("SOURCE_MANIFEST.json").exclusions,manifestExclusions));
 const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
 check("actual_dedicated_f1_snapshot",eq(claim,{taskId:"p196-r64-eight18-alias-repair-native-48-4-4",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798323615720,status:"active",resultEventId:null,updatedAt:1798322715720}));
 check("claim_not_live_or_activation",j("ACTUAL_NATIVE_CLAIM.json").snapshot_not_live_lease_assertion===true&&j("ACTUAL_NATIVE_CLAIM.json").native_authorization===false&&j("ACTUAL_NATIVE_CLAIM.json").activation_delegated===false&&p.native_task_fence===1);
 check("fresh_task_not_old_fence_substitution",claim.taskId!==j("ACTUAL_NATIVE_CLAIM.json").previous_task_snapshot.taskId&&j("ACTUAL_NATIVE_CLAIM.json").previous_task_snapshot.fence===4);
 const config=j("ALIAS_CONFIG_DELTA.json"),before={...prior},after={...p};delete before.files;delete after.files;
 check("exact_complete_config_before_after",eq(config.before,before)&&eq(config.after,after));
 const restored=JSON.parse(JSON.stringify(after));for(const g of config.groups)restored[g.field]=g.before;
 check("whole_config_inverse",eq(restored,before)&&config.groups.length===req.inverse_groups.config_non_file&&config.whole_inverse_exact===true);
 for(const [kind,current,old]of [["CONTROLLER",ctrl,oldCtrl],["WORKFLOW",workflow,oldWorkflow]]){
  const delta=j("ALIAS_"+kind+"_DELTA.json");let forward=old,reverse=current;
  check(kind+"_exact_identity_pins",rowEq(delta.before,fp(old))&&rowEq(delta.after,fp(current)));
  for(const g of delta.groups){check(kind+"_forward_count:"+g.label,forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
  for(const g of delta.groups.slice().reverse()){check(kind+"_inverse_count:"+g.label,reverse.split(g.after).length-1===g.occurrences);reverse=reverse.split(g.after).join(g.before);}
  check(kind+"_whole_forward_inverse",forward===current&&reverse===old&&delta.whole_forward_exact&&delta.whole_inverse_exact);
 }

 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
 const main=s=>s.slice(s.indexOf("def bind_restored("));
 const accepted=s=>s.slice(s.indexOf("def validate_reviewed_original46"),s.indexOf("def preflight("));
 check("unchanged_exact3921_native_unit",native(ctrl)===native(oldCtrl)&&fp(native(ctrl)).bytes===3921&&fp(native(ctrl)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("unchanged_entire_restoration_and_main",main(ctrl)===main(oldCtrl)&&fp(main(ctrl)).sha256==="5f93fbb93fbac00bda2fed8d2077bbe3434be92484c08b0fc95e2703128329f9");
 check("unchanged_complete_accepted_authority_functions",accepted(ctrl)===accepted(oldCtrl));
 check("all18_code_fields_exact",req.approved_code_files.length===18&&eq(Object.keys(req.approved_code_sha256).sort(),req.approved_code_files.slice().sort()));
 for(const path of req.approved_code_files){check("code_hash:"+path,req.approved_code_sha256[path]===p.files[path]&&(path==="run_gate.py"||p.files[path]===priorReview.approved_code_sha256[path]));}
 check("current_strict_task_fence_guard",ctrl.includes('TASK = "p196-r64-eight18-alias-repair-native-48-4-4"')||ctrl.includes("TASK = 'p196-r64-eight18-alias-repair-native-48-4-4'"));
 check("current_strict_fence1",ctrl.includes('claim["fence"] == pins.get("native_task_fence") == 1')&&!ctrl.includes('claim["fence"] == pins.get("native_task_fence") == 4'));
 check("current_approval_guard",ctrl.includes("PASS_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE")&&req.required_approval_status==="PASS_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("actual_review_boundary_field_guard",ctrl.includes('"Seven_restore_only": True')&&!ctrl.includes('source_review["current_accepted_boundary"]["seven_restore_only"]'));
 check("complete_old_and_new_source_grafts",ctrl.includes('len(repair_bodies["rows"]) == 191')&&ctrl.includes('len(alias_bodies["rows"]) == 112')&&ctrl.includes('packet / "alias_source/reviews"'));
 const start=oldCtrl.indexOf("CODE = "),end=oldCtrl.indexOf("EXACT_HELPERS",start),cstart=ctrl.indexOf("CODE = "),cend=ctrl.indexOf("EXACT_HELPERS",cstart);
 check("complete_CODE_selection_unchanged",start>=0&&end>start&&oldCtrl.slice(start,end)===ctrl.slice(cstart,cend));
 for(const path of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED48_HANDOFF.json","ACTUAL47_BASELINE_PRESERVATION.json","SOURCE_INPUT_INTERFACE.json","SEVEN_PROVIDER_ADAPTER.json","SEVEN_ACCEPTED_COMPONENT.json","SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json"]){check("unchanged_critical:"+path,rowEq(by.get(path),oldMap.get(path)));}
 check("runtime_and_closure_exact",eq(p.runtime,prior.runtime)&&eq(p.closure,prior.closure)&&p.closure.expected_import_count===48);
 const manifest=j("accepted_imports.json"),closure=j("EXACT_SOURCE_CLOSURE.json"),oldClosure=j("prior/alias_failed_f4/EXACT_SOURCE_CLOSURE.json");
 check("exact48_operative_input_records",manifest.imports.length===48&&manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0);
 check("exact52_88_5_closure",closure.accepted_inputs===48&&closure.pending_inputs===0&&closure.new_modules===4&&closure.endpoints===4&&closure.native_stages===12&&closure.total_nodes===52&&closure.project_edges===88&&closure.standard_edges===5);
 for(const k of ["accepted_graph","target_graph","graph"])check("unchanged_graph:"+k,eq(closure[k],oldClosure[k]));
 check("current_closure_source_review",closure.current_source_review==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2");
 const input=j("alias_source/INPUT_BINDINGS.json"),oldInput=j("current_repair/INPUT_BINDINGS.json");
 check("source_input48_records_exact",input.accepted_inputs===48&&eq(input.accepted_records,oldInput.accepted_records)&&eq(input.accepted_provider_maps,oldInput.accepted_provider_maps));
 const seven=j("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json");
 check("genuine_seven_restore_only",seven.status==="GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION"&&seven.accepted_modules===1&&seven.accepted_endpoints===1&&seven.branch_closure_count_after===48&&input.current_seven_admission.commit==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
 check("seven_not_selected_for_new_native",p.targets.length===4&&!p.targets.some(x=>x.module===manifest.imports[47].module));
 const endpoints=j("ENDPOINTS.json").endpoints,contracts=j("TARGET_CONTRACTS.json").targets,sourceBinding=j("SOURCE_REVIEW_BINDING.json");
 check("four_source_review_descriptors",Object.keys(p.source_authorities).length===4&&eq(p.source_authorities,sourceBinding.source_authorities)&&eq(sourceBinding.ordered_targets,p.targets.map(x=>x.module)));
 const sourceTargets=j("alias_source/TARGETS.json"),sourceDelta=j("alias_source/SOURCE_DELTA.json");
 for(let n=0;n<4;n++){
  const t=p.targets[n],st=sourceTargets[n],contract=contracts[n],e=endpoints[n],a=p.source_authorities[t.module],r=j(a.file),pub=j(a.public_file);
  const source=f[t.source_file],audit=f[t.audit_file],marker="theorem "+t.endpoints[0].split(".").pop();
  const type=source.split(marker)[1].split(" := by")[0],literal=audit.split("\nexample")[1].split(" :=")[0],telescope=type.split(" :\n")[0];
  check("target_order_and_module:"+n,t.module===st.module&&t.module===contract.module&&t.module===e.module&&t.module===r.module&&t.module===pub.module&&t.endpoints.length===1&&t.endpoints[0]===st.endpoint&&t.endpoints[0]===e.endpoint&&r.endpoint===e.endpoint&&pub.endpoint===e.endpoint);
  check("genuine_source_schema:"+n,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088"&&a.review_commit==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2"&&a.check_count===3126&&r.static_verification.check_count===3126&&eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.native_acceptance===false&&r.control_approval===false);
  check("actual_source_boundary_schema:"+n,eq(r.current_accepted_boundary,{accepted_inputs:48,Seven_restore_only:true,pending_selected_targets:4,closure_nodes:52,project_edges:88,standard_edges:5})&&eq(r.shared_chain_scope,{accepted_inputs:48,new_modules:4,endpoints:4,prospective_native_stages:12}));
  check("current_source_hashes:"+n,fp(source).sha256===t.source_sha256&&fp(source).bytes===t.source_bytes&&t.source_sha256===st.source.sha256&&r.source.sha256===t.source_sha256&&pub.source.sha256===t.source_sha256&&r.source.bytes===t.source_bytes&&pub.source.bytes===t.source_bytes);
  check("current_audit_hashes:"+n,fp(audit).sha256===t.audit_sha256&&fp(audit).bytes===t.audit_bytes&&t.audit_sha256===st.audit.sha256&&r.audit.sha256===t.audit_sha256&&pub.audit.sha256===t.audit_sha256&&r.audit.bytes===t.audit_bytes&&pub.audit.bytes===t.audit_bytes);
  check("operative_review_exact_copy:"+n,f[a.file]===f["alias_source/reviews/"+st.name+"/INDEPENDENT_SOURCE_REVIEW.json"]&&fp(f[a.file]).sha256===a.sha256&&fp(f[a.file]).bytes===a.bytes&&fp(f[a.public_file]).sha256===a.public_sha256);
  check("operative_source_audit_exact_copy:"+n,source===f["alias_source/"+t.source_file]&&audit===f["alias_source/"+t.audit_file]);
  check("full_source_type:"+n,type===r.complete_source_type&&type===pub.complete_source_type&&type===e.literal_type&&fp(type).sha256===e.literal_type_sha256);
  check("full_literal_audit_type:"+n,literal===r.complete_literal_audit_type&&literal===pub.complete_literal_audit_type&&literal===e.audit_literal_type&&fp(literal).sha256===e.audit_literal_type_sha256);
  check("full_telescope_and_initial_LF:"+n,telescope===r.public_telescope&&telescope===pub.public_telescope&&telescope===e.public_telescope&&literal.split(" :\n")[0]===telescope&&type.startsWith("\n")&&!type.startsWith("\n\n")&&literal.startsWith("\n")&&!literal.startsWith("\n\n"));
  check("original17_14_five:"+n,[r,pub,e].every(x=>x.original_binders===17&&x.original_premises===14&&x.conclusion_implications===5));
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
  check("exact_source_audit_imports:"+n,eq(imports(source),t.source_imports)&&eq(imports(audit),t.audit_imports)&&eq(t.audit_imports,[t.module])&&eq(closure.target_graph[t.module],t.source_imports));
  check("exact_axiom_output_contract:"+n,prints(source).length===contract.compile_print_axioms&&prints(audit).length===1&&contract.audit_print_axioms===1&&eq(prints(audit),[t.endpoints[0]]));
  check("unchanged_literal_audit:"+n,rowEq(by.get(t.audit_file),oldMap.get(t.audit_file)));
  if(n>=2)check("unchanged_source:"+n,rowEq(by.get(t.source_file),oldMap.get(t.source_file)));
  else{const g=sourceDelta.groups[n],old=f["prior/alias_failed_f4/"+t.source_file];check("exact_two_alias_forward_inverse:"+n,old.split(g.old).length-1===1&&source.split(g.new).length-1===1&&old.replace(g.old,g.new)===source&&source.replace(g.new,g.old)===old&&g.new.replace("    change T B N 9 = _ at h\n","")===g.old&&fp(source).bytes-fp(old).bytes===28);}
 }
 check("exact56_source_bytes_only",sourceDelta.groups.length===2&&sourceDelta.total_added_bytes===56&&eq(sourceDelta.unchanged_source_targets,["exclusion","joint"]));

 const grafts=[["ALIAS_SOURCE_GRAFT.json","ALIAS_SOURCE_BODY_BINDINGS.json","alias_source/","9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2","2fe749139d122cdd57db87ee123197741da4e440",112],["ALIAS_ROOT_AUTHENTICATION.json","ALIAS_ROOT_AUTHENTICATION.json","alias_root_authentication/","fbb44a163beb94f7fe66120d54aab12b55bc03b7","9a33a55f19eb27e972a6bc89336f0d29c53e9e14",5],["ALIAS_ORIGINAL_FAILURE_BINDINGS.json","ALIAS_ORIGINAL_FAILURE_BINDINGS.json","alias_original_failure/","201c9cad459b43367f0020b63573d9ba64df5efb","6a11bfa4137434486b692a7219b66cdd9c5e4831",19]];
 for(const[meta,map,prefix,commit,tree,count]of grafts){const g=j(meta),m=j(map);check("graft_scope:"+prefix,g.commit===commit&&g.packet_tree===tree&&g.files===count&&m.rows.length===count&&m.current_prefix===prefix&&H.buildGitTree(m.rows,H).sha===tree);check("graft_exact_path_set:"+prefix,eq(rows.filter(r=>r.path.startsWith(prefix)).map(r=>r.path.slice(prefix.length)).sort(),m.rows.map(r=>r.path).sort()));for(const r of m.rows)check("graft_row:"+prefix+r.path,rowEq(by.get(prefix+r.path),r)&&rowEq(fp(f[prefix+r.path]),r));}
 const aliasMain=j("alias_source/INDEPENDENT_SOURCE_REVIEW.json"),auth=j("alias_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 check("genuine_current_root_authentication",auth.status==="PASS_ROOT_GENUINE_SOURCE_REVIEW_AUTHENTICATION"&&auth.candidate.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088"&&auth.review_commit==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2"&&auth.independent_records===3126&&auth.independent_failed===0&&auth.author_records===533&&auth.independent_whole_report_exact===true&&auth.author_whole_report_exact===true);
 check("exact_root_reproduced_independent_report",f["alias_root_authentication/REPRODUCED_INDEPENDENT_DATA_CHECKS.json"]===f["alias_source/INDEPENDENT_DATA_CHECKS.json"]);
 check("complete_genuine_current_source_report",aliasMain.schema===1&&aliasMain.status==="PASS_UNCOMPILED"&&aliasMain.candidate.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088");
 const failure=j("alias_original_failure/ROOT_ORIGINAL_FAILURE.json"),orig=failure.original.original,raw=j("alias_original_failure/RAW_LOG_RECEIPT.json"),run=j("alias_original_failure/selected_originals/r64-eight18-twelfth-fourteenth-repair-native/evidence/run.json");
 check("actual_failed_original_identity",eq(orig,{run:52013354734,job:160820633841,attempt:1,head:"7261e928086e9134b7f68ca1412bbea743b64c4b"})&&failure.source_commit===orig.head&&failure.status==="ACTUAL_NATIVE_FAILURE_NO_NEW_ACCEPTANCE"&&eq(failure.scope,scope));
 check("actual_failed_original_not_accepted",failure.accepted_inputs_before===48&&failure.accepted_inputs_after===48&&failure.new_accepted_modules===0&&failure.new_accepted_endpoints===0&&failure.actual_native_stages===1&&failure.actual_stage.returncode===1&&failure.actual_stage.module===p.targets[0].module&&eq(failure.unattempted_targets,p.targets.slice(1).map(x=>x.module)));
 check("actual_original_log_closed",failure.original.LOG===1&&failure.original.LOG_closed===true&&failure.original.ART===0&&fp(f["alias_original_failure/ORIGINAL_JOB_LOG.txt"]).sha256==="38aff9b4d68fc736103771dee5f8a573e6e69b87990505d88d192904a56219aa");
 check("actual_compile_diagnostic_exact",fp(f["alias_original_failure/selected_originals/r64-eight18-twelfth-fourteenth-repair-native/evidence/OuterElevenTenEightEighteenTwelfthZero.compile.log"]).sha256==="7c0037f71d3b504aa4a3ecea3562a77c08d7ae13a0921da8674a0658631b78b5");
 check("one_failed_stage_zero_new_objects",run.status==="failed"&&run.source_commit===orig.head&&run.native_processes_started===1&&run.native_launch_attempts===1&&run.stages.length===1&&run.stages[0].returncode===1&&run.targets.length===0&&eq(run.stages[0].postcheck.new_object_hashes,{}));
 check("original48_and5151_preservation_passed",run.latest_postcheck.status==="passed"&&run.latest_postcheck.accepted_import_count===48&&run.latest_postcheck.actual_link_count===48&&run.latest_postcheck.runtime.status==="passed"&&run.latest_postcheck.runtime.actual_entries===5151&&run.latest_postcheck.runtime.declared_records===5145&&eq(run.latest_postcheck.runtime.missing,[])&&eq(run.latest_postcheck.runtime.extra,[])&&eq(run.latest_postcheck.runtime.changed,[])&&eq(run.latest_postcheck.mode_failures,[]));
 check("original_nulls_preserved",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true&&run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
 const policy=j("OUTPUT_AND_PRESERVATION_POLICY.json"),exportModel=j("PIN_EXPORT_DATA_MODEL.json");
 check("projection27_and_existing16MiB",policy.projection_paths.length===27&&policy.projection_bound_bytes===16777216&&policy.outer_minutes===360&&workflow.includes("timeout-minutes: 360")&&workflow.includes("16*1024*1024"));
 for(const path of policy.projection_paths)check("projection_path:"+path,workflow.includes(JSON.stringify(path)+":"));
 for(const t of p.targets){const name=t.module.split(".").pop(),sourcePath="r64-eight18-alias-repair-native/lean/"+t.module.replaceAll(".","/")+".lean",auditPath="r64-eight18-alias-repair-native/lean/Audits/"+name+".lean";check("projection_source_spec:"+name,workflow.includes(JSON.stringify(sourcePath)+":"+JSON.stringify({bytes:t.source_bytes,sha256:t.source_sha256})));check("projection_audit_spec:"+name,workflow.includes(JSON.stringify(auditPath)+":"+JSON.stringify({bytes:t.audit_bytes,sha256:t.audit_sha256})));}
 check("same_retained_upload_label",workflow.includes("name: f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}"));
 check("fresh_workflow_schema_and_route",workflow.includes("p196-r64-eight18-alias-repair-native-v1")&&workflow.includes("research/f86-eight18-alias-repair-native-20261225")&&workflow.includes(".github/workflows/research-f86-eight18-alias-repair-native-20261225.yml")&&!workflow.includes("eight18-twelfth-fourteenth-repair"));
 const omissions=rows.filter(r=>r.path!=="gate_pins.json"&&r.path.endsWith(".olean")).map(r=>r.path);
 check("exact_historical_object_export_omissions",eq(exportModel.omitted_paths,omissions)&&exportModel.omitted_pin_rows===6&&exportModel.all_pin_rows_checked===rows.length-1&&exportModel.bootstrap_files===rows.length&&exportModel.native_execution===0&&exportModel.archive_execution===0);
 const fin=j("FINALIZATION_CONTRACT.json");
 check("root_only_finalization",fin.status==="DISABLED_REQUIRES_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW"&&eq(fin.scope,scope)&&eq(fin.limits,limits)&&fin.roles.author==="root/audit_existing"&&fin.roles.independent_reviewer==="root/cap_continuation"&&fin.roles.finalizer_activator_original_collector==="root"&&fin.allowed_root_finalization.active_workflow.includes("fence1"));
 check("roles_and_no_self_control_approval",j("ALIAS_SOURCE_HISTORY.json").source_author==="root/cap_continuation"&&j("ALIAS_SOURCE_HISTORY.json").genuine_source_reviewer==="root/audit_existing"&&j("ALIAS_SOURCE_HISTORY.json").current_control_author==="root/audit_existing"&&j("ALIAS_SOURCE_HISTORY.json").current_control_reviewer.includes("root/cap_continuation"));
 check("historical_full_reports_not_relabelled",j("ALIAS_BASELINE_AUTHORITY.json").historical_full_author_report.rerun===false&&j("ALIAS_BASELINE_AUTHORITY.json").historical_f4_bounded_report.rerun===false&&j("ALIAS_HISTORY_BOUNDARY.json").no_historical_receipt_relabeling===true);
 check("author_execution_zero",Object.values(j("ALIAS_SCOPE.json").execution).every(x=>x===0)&&j("READINESS.json").new_native_attempts===0&&j("READINESS.json").current_control_review===null);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL":"PASS",check_count:checks.length,failed,checks,scope,limits,current_files:rows.length,whole_text_inputs:recipe.whole_text_paths.length,immutable_approval_count:rows.length-2,code_hashes:18,source_status:"PASS_UNCOMPILED",current_control_approval:false,native_acceptance:false,execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0},qualification:"Pure DATA author verification. Historical complete f4 controls and exact unchanged body identities are reused explicitly; no fresh complete binary inventory or project/native execution is claimed."};
}
