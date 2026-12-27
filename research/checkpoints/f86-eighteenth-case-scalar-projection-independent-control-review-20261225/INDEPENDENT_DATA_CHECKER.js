"use strict";
function verifyScalarProjectionControls(input,H){
 const {files,rows,git,baseline_rows,author_report_text,author_readback}=input,records=[];
 const check=(id,pass)=>records.push({id,pass:pass===true}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=s=>H.fingerprint(s);
 const B=p=>{if(typeof files[p]!=="string")throw Error("Missing whole control input "+p);return files[p];},J=p=>JSON.parse(B(p));
 const id=r=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}),count=(s,t)=>s.split(t).length-1;
 const actual=git.packet.tree.filter(r=>r.type==="blob"),rm=new Map(rows.map(r=>[r.path,r])),am=new Map(actual.map(r=>[r.path,r]));
 const pins=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),history="history/case59_context_timeout_actual/",oldPins=J(history+"gate_pins.json");
 const code=B("run_gate.py"),oldCode=B(history+"run_gate.py"),work=B("WORKFLOW.yml"),oldWork=B(history+"WORKFLOW.yml");
 const scope={accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check("candidate_commit",git.raw.sha==="0d106300ef46d21ea0a2ca0413605beab671b2e2");
 check("actual_sole_parent",eq(git.raw.parents.map(p=>p.sha),["4d2ce64485c0de9f8e24e25f09242a9c42c73651"]));
 check("actual_whole_tree",git.raw.tree.sha==="b2df9ad61355c01e615865d1a4c3a6278c810abf");
 check("actual_complete_packet",git.packet.sha==="15f5b87516275a2fc2dcd5207aaae55068f113b7"&&git.packet.truncated===false);
 check("4478_unique_actual_leaves",rows.length===4478&&actual.length===4478&&rm.size===4478&&am.size===4478);
 check("all_actual_modes_sizes_blobs",rows.every(r=>{const a=am.get(r.path);return a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1;}));
 check("computed_current_packet_tree",H.buildGitTree(rows,H).sha===git.packet.sha);
 for(const kind of ["current","early"])for(const level of ["Top","Research","Checkpoints"]){const t=git[kind+level];check("actual_tree:"+kind+level,t.truncated===false&&H.hashEntries(t.tree,H)===t.sha);}
 for(const [level,name,next]of [["Top","research","Research"],["Research","checkpoints","Checkpoints"],["Checkpoints","f86-eighteenth-case-scalar-projection-native-20261225",null]]){
  check("outside_unchanged:"+level,eq(git["current"+level].tree.filter(r=>r.path!==name),git["early"+level].tree.filter(r=>r.path!==name)));
  for(const kind of ["current","early"])check("path_spine:"+kind+level,git[kind+level].tree.find(r=>r.path===name)?.sha===(next?git[kind+next].sha:(kind==="current"?git.packet.sha:git.earlyPacket.sha)));
 }
 check("early_raw_join",git.earlyRaw.sha===git.raw.parents[0].sha&&git.earlyRaw.tree.sha===git.earlyTop.sha);
 const early=git.earlyPacket.tree.filter(r=>r.type==="blob"),em=new Map(early.map(r=>[r.path,r]));
 check("early_nine_complete",git.earlyPacket.truncated===false&&early.length===9&&git.earlyPacket.sha==="de30bd4b1092e2995e67f5ab3461903e22cb2949");
 check("actual4469_additions",actual.filter(r=>!em.has(r.path)).length===4469);
 check("exact_four_modifications",eq(early.filter(r=>am.get(r.path)?.sha!==r.sha||am.get(r.path)?.mode!==r.mode).map(r=>r.path).sort(),["CURRENT_ORIGINAL_INPUT_CONTRACT.json","PREPARATION_STATUS.json","SCALAR_CONTROLLER_DELTA.json","run_gate.py"]));
 check("no_deleted_early_paths",early.every(r=>am.has(r.path)));
 check("complete_nine_early_history",early.every(r=>{const a=am.get("history/scalar_preparation/"+r.path);return a&&a.sha===r.sha&&a.mode===r.mode&&a.size===r.size;}));
 check("normal_compare_capped_qualified",git.normal_file_count===300);
 for(const [p,text]of Object.entries(files)){const r=rm.get(p);check("whole_current_text:"+p,!!r&&eq(id(fp(text)),id(r)));}
 check("4477_file_pins",Object.keys(pins.files).length===4477&&eq(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
 check("all_pins_equal_rows",rows.every(r=>r.path==="gate_pins.json"?fp(B(r.path)).sha256===r.sha256:pins.files[r.path]===r.sha256));
 const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("4476_immutable_approvals",Object.keys(immutable).length===4476&&req.immutable_approval_count===4476&&eq(req.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"]));
 const map=J("SCALAR_FILE_BINDINGS.json"),excluded=map.excluded_self_seal_paths;
 check("current_self_excluding_body_map",eq(excluded,["SCALAR_FILE_BINDINGS.json","SCALAR_FINAL_MAP_SEAL.json","gate_pins.json"])&&map.rows.length===4475&&map.all_files_total===4478);
 check("all_body_map_rows",new Set(map.rows.map(r=>r.path)).size===4475&&map.rows.every(r=>rm.has(r.path)&&eq(id(r),id(rm.get(r.path))))&&eq(map.rows.map(r=>r.path).sort(),rows.filter(r=>!excluded.includes(r.path)).map(r=>r.path).sort()));
 const noFiles=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files")),pinProjection=J("SCALAR_PIN_PROJECTION.json"),config=J("CONFIG_DELTA.json");
 check("exact_nonfile_projection",eq(pinProjection,noFiles(pins))&&eq(config.before,noFiles(oldPins))&&eq(config.after,noFiles(pins)));
 let cfg=JSON.parse(JSON.stringify(config.before));
 check("thirteen_config_groups",config.groups.length===13&&new Set(config.groups.map(g=>g.key)).size===13);
 for(const g of config.groups){check("config_before:"+g.key,eq(cfg[g.key],g.before));cfg[g.key]=g.after;}
 check("whole_config_forward",eq(cfg,config.after));for(const g of config.groups.slice().reverse()){check("config_after:"+g.key,eq(cfg[g.key],g.after));cfg[g.key]=g.before;}check("whole_config_inverse",eq(cfg,config.before));
 const preserved=J("SCALAR_BASELINE_PRESERVATION.json"),bm=new Map(baseline_rows.map(r=>[r.path,r]));
 check("actual_baseline_4106",baseline_rows.length===4106&&bm.size===4106&&H.buildGitTree(baseline_rows,H).sha==="79df7e03465e95fec7b89f2c670924b3cbed90ad");
 check("all4106_exact_baseline_carriers",preserved.rows.length===4106&&new Set(preserved.rows.map(r=>r.original_path)).size===4106&&preserved.rows.every(r=>bm.has(r.original_path)&&rm.has(r.current_path)&&eq(id(r),id(bm.get(r.original_path)))&&eq(id(r),id(rm.get(r.current_path)))));
 check("baseline4084_unchanged22_archived",preserved.rows.filter(r=>r.original_path===r.current_path).length===4084&&preserved.rows.filter(r=>r.original_path!==r.current_path).length===22);
 check("both_old_attempts_failed",preserved.both_original_attempts_failed===true&&preserved.old_run_accepted_as_success===false&&preserved.baseline.custody==="0730298a3deebaf44a4b281832e2c356ce49d6ff"&&preserved.baseline.returncode===124&&preserved.baseline.compile_log_bytes===0&&preserved.baseline.object===null&&preserved.baseline.admission===null);

 for(const [name,before,after,n]of [["CONTROLLER_DELTA.json",oldCode,code,16],["WORKFLOW_DELTA.json",oldWork,work,9]]){
  const d=J(name);check("delta_group_count:"+name,d.groups.length===n);
  check("delta_whole_identities:"+name,eq(id(fp(before)),id(d.before))&&eq(id(fp(after)),id(d.after)));
  let x=before;for(const g of d.groups){check("delta_unique_forward:"+name+":"+g.id,count(x,g.before)===g.occurrences);x=x.split(g.before).join(g.after);}check("delta_whole_forward:"+name,x===after);
  for(const g of d.groups.slice().reverse()){check("delta_unique_inverse:"+name+":"+g.id,count(x,g.after)===g.occurrences);x=x.split(g.after).join(g.before);}check("delta_whole_inverse:"+name,x===before);
 }
 const span=(s,a,b)=>{const i=s.indexOf(a),j=b?s.indexOf(b,i):-1;if(i<0||(b&&j<0))throw Error("Missing exact reviewed unit");return b?s.slice(i,j):s.slice(i);};
 for(const [name,a,b]of [["prior_admission","def validate_reviewed_eighteenth58(","def validate_current_source_boundary("],["restoration","def bind_restored(","def main("],["native_main","def main(",null]])check("whole_unchanged:"+name,span(code,a,b)===span(oldCode,a,b));
 const native=span(code,"        def stage(target, stage_name, command, new_object=None):",'        need(len(record["targets"]) == 1 and len(record["stages"]) == 3');
 check("native3921_exact",fp(native).bytes===3921&&fp(native).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("all_current_code_keys_exist",req.code_files.length===12&&new Set(req.code_files).size===12&&req.code_files.every(p=>Object.hasOwn(pins.files,p)&&req.approved_code_sha256[p]===pins.files[p]));
 check("historical_code_domain_not_current",code.includes('prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in baseline.CODE}')&&!code.includes('prior_pins["files"][n] for n in CODE'));
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED59_HANDOFF.json","EXACT_SOURCE_CLOSURE.json"])check("exact_baseline_input:"+p,fp(B(p)).sha256===oldPins.files[p]);
 check("unchanged_runtime_descriptor",eq(pins.runtime,oldPins.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145);
 check("exact_caps",eq(pins.limits,limits)&&eq(req.limits,limits)&&eq(oldPins.limits,limits)&&code.includes("WALL_SECONDS = helper.WALL_SECONDS"));
 check("disabled_exact_scope",pins.enabled===false&&eq(pins.new_scope,scope)&&eq(req.approved_scope,scope)&&eq(pins.activation_blockers,["CURRENT_GENUINE_CONTROL_REVIEW_PENDING"]));
 const pending=J("INDEPENDENT_CONTROL_REVIEW.json");
 check("pending_control_not_approval",pending.status==="PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW"&&pending.approved===false&&pending.native_acceptance===null);
 check("required_current_status",req.required_status==="PASS_EIGHTEENTH_CASE_SCALAR_PROJECTION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&code.includes('"'+req.required_status+'"'));
 check("exact_review_descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files[pins.control_review.file]);
 check("exact_closure_descriptor",eq(pins.closure,{file:"accepted_imports.json",sha256:pins.files["accepted_imports.json"],expected_import_count:59}));
 check("immutable_approval_guard",code.includes('review.get("approved_immutable_input_sha256") == immutable')&&code.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}'));
 check("workflow_handoff_guards",code.includes('review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]')&&code.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED59_HANDOFF.json"]'));
 const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
 check("exact_task_issuance",eq(claim,req.current_claim)&&claim.taskId==="p196-r64-eighteenth-case-scalar-projection-native-59-1-1"&&claim.owner==="bowen"&&claim.agentNumber===64&&claim.fence===1&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798364204533&&claim.expiresAt===1798365104533);
 check("issuance_not_live_authority",req.claim_is_snapshot_root_live_check_required===true&&J("ACTUAL_NATIVE_CLAIM.json").private_session_included===false);
 check("strict_current_fence",pins.native_task_fence===1&&code.includes('NATIVE_FENCE = 1')&&code.includes('type(claim.get("fence")) is int and claim["fence"] == NATIVE_FENCE')&&code.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == NATIVE_FENCE'));
 check("fresh_owned_route",pins.proposed_branch==="research/f86-eighteenth-case-scalar-projection-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eighteenth-case-scalar-projection-native-20261225.yml"&&work.includes("branches: ["+pins.proposed_branch+"]"));
 check("first_attempt_only",code.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&work.includes("github.run_attempt == 1")&&work.includes("cancel-in-progress: false"));
 const target=pins.targets[0],ep=J("ENDPOINTS.json").endpoints[0],source=B(target.source_file),audit=B(target.audit_file),authority=pins.source_authorities[target.module],review=J(authority.file),companion=J(authority.bindings_file);
 check("one_exact_target",pins.targets.length===1&&J("TARGETS.json").targets.length===1&&eq(target,J("TARGETS.json").targets[0])&&J("ENDPOINTS.json").endpoints.length===1);
 check("new_target_same_public_endpoint",target.module===oldPins.targets[0].module&&eq(target.endpoints,oldPins.targets[0].endpoints)&&target.label==="EighteenthCaseScalarProjection");
 check("new_source_exact",fp(source).bytes===99899&&fp(source).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7"&&target.source_sha256===fp(source).sha256);
 check("full_audit_exact",fp(audit).bytes===13914&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"&&target.audit_sha256===oldPins.targets[0].audit_sha256);
 check("genuine_current_source_review",fp(B(authority.file)).sha256==="27549ab7cdcb326c242ab8f7d0b292e09a5e46696d4d72efe4c6bde07dfc9276"&&authority.review_commit==="ff9289c85543b7c981d1df0e3806e03d834065e9"&&review.status==="PASS_UNCOMPILED");
 check("four_key_main_candidate",eq(Object.keys(review.candidate).sort(),["commit","packet_tree","root","whole_tree"])&&review.candidate.commit==="a223cfcb0f566c413e8e4d089dd08f42aa564d7f"&&eq(review.candidate,authority.bindings_candidate));
 check("actual_six_key_companion_schema",eq(Object.keys(companion).sort(),["actual247_identity_map_file","complete_text_inputs","current_candidate","historical_unselected_199_not_fresh_reads","root","schema"]));
 check("companion_literal_candidate_root",companion.current_candidate===review.candidate.commit&&companion.root===review.candidate.root&&companion.complete_text_inputs.length===48&&new Set(companion.complete_text_inputs.map(r=>r.path)).size===48&&companion.historical_unselected_199_not_fresh_reads===true);
 check("companion_guard_exact_current_schema",code.includes('set(pair_bindings) == {"schema","current_candidate","root","complete_text_inputs",')&&code.includes('pair_bindings["current_candidate"] == authority["companion_current_candidate"] == authority["candidate_commit"]'));
 for(const role of ["source","audit"]){const r=companion.complete_text_inputs.find(r=>r.path===review[role].file);check("companion_current_row:"+role,!!r&&eq(id(r),id(review[role]))&&fp(role==="source"?source:audit).sha256===r.sha256);}
 const marker="theorem "+target.endpoints[0].split(".").slice(-1)[0],st=source.split(marker)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
 check("whole_source_and_audit_types",st===review.complete_source_type&&st===review.full_type&&st===ep.literal_type&&at===review.complete_literal_audit_type&&at===review.full_literal_type&&at===ep.audit_literal_type);
 check("whole_initial_LF_telescope",review.public_telescope.startsWith("\n")&&review.public_telescope===ep.public_telescope&&st.startsWith(ep.public_telescope)&&at.startsWith(ep.public_telescope));
 check("original17_14_five_no_added_premises",review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5&&review.original_conclusion_implications===5&&eq(review.additional_public_premises,[])&&eq(ep.additional_public_premises,[]));
 check("proof_changed_statement_unchanged",review.public_statement_unchanged===true&&review.public_proof_changed===true&&review.entire_public_suffix_unchanged===false);
 check("source_only_not_native",review.native_acceptance===null&&review.new_object===null&&ep.native_acceptance===null);

 const rootDesc=J("CURRENT_ROOT_SOURCE_AUTHORITY.json"),root=J(rootDesc.file);
 check("genuine_root_authentication_identity",rootDesc.commit==="c6d9a34677281d485aa4c463891a9e193bb87335"&&fp(B(rootDesc.file)).sha256==="0d4508d694a0837d6e40e791a406f96cef09d3e2bfb2d90c9fe183a2ff883eab"&&eq(id(fp(B(rootDesc.file))),id(rootDesc.identity)));
 check("root_actual_source_schema",root.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&eq(root.candidate,review.candidate)&&root.genuine.commit===authority.review_commit&&root.genuine.main.sha256===fp(B(authority.file)).sha256&&root.genuine.bindings.sha256===fp(B(authority.bindings_file)).sha256);
 check("root_full_types_and_telescope",root.full_source_type===st&&root.full_literal_type===at&&root.public_telescope===ep.public_telescope);
 check("root_scope_source_only",eq(root.scope,{accepted_inputs:59,pending_inputs:0,new_modules:1,endpoints:1,nodes:60,project_edges:97,standard_edges:5,original_binders:17,original_premises:14,conclusion_implications:5,additional_public_premises:[]})&&root.compiled===false&&root.approved_for_native===false&&root.native_acceptance===null&&root.new_object===null);
 for(const [key,value]of Object.entries(rootDesc.exact_top_level_fields))check("actual_root_field:"+key,eq(root[key],value));
 const rootReport=J("scalar_root_source_authentication/ROOT_BOUNDED_SOURCE_CHECKS.json");
 check("actual_root38_check_schema",rootReport.check_count===38&&Array.isArray(rootReport.failed)&&rootReport.failed.length===0&&rootReport.checks.length===38&&rootReport.checks.every(x=>x.pass===true));
 check("root_old_suites_not_rerun",root.reproduction.Root_reexecuted1464===false&&root.reproduction.Root_reexecuted549===false&&root.reproduction.historical_suites_reexecuted===false);
 const grafts=J("SOURCE_CURRENT_BINDINGS.json").grafts,expectedGrafts={"scalar_source":["a223cfcb0f566c413e8e4d089dd08f42aa564d7f","9f54f67bf9a83eefd11f0d2a7fe0fa6e64caeb37",247],"scalar_source_review":["ff9289c85543b7c981d1df0e3806e03d834065e9","fa1a251dd2b37cdbdf31920c1d0a37ad1a1eb512",67],"scalar_root_source_authentication":["c6d9a34677281d485aa4c463891a9e193bb87335","49aa7df5480d888821162a1d427e7c01a7e370e2",6]};
 check("exact_three_graft_prefixes",grafts.length===3&&eq(grafts.map(g=>g.prefix).sort(),Object.keys(expectedGrafts).sort()));
 for(const g of grafts){const e=expectedGrafts[g.prefix];check("actual_complete_graft:"+g.prefix,!!e&&g.commit===e[0]&&g.packet_tree===e[1]&&g.file_count===e[2]&&g.rows.length===e[2]&&H.buildGitTree(g.rows,H).sha===e[1]&&g.rows.every(r=>rm.has(g.prefix+"/"+r.path)&&eq(id(r),id(rm.get(g.prefix+"/"+r.path)))));}
 const covered=new Set(Object.keys(files));for(const r of preserved.rows)covered.add(r.current_path);for(const g of grafts)for(const r of g.rows)covered.add(g.prefix+"/"+r.path);for(const r of early)covered.add("history/scalar_preparation/"+r.path);
 check("all4478_identity_coverage_union",covered.size===4478&&rows.every(r=>covered.has(r.path)));
 const manifest=J("accepted_imports.json"),graph=J("EXACT_SOURCE_CLOSURE.json");
 check("exact59_unique_accepted_modules",manifest.imports.length===59&&new Set(manifest.imports.map(r=>r.module)).size===59&&!manifest.imports.some(r=>r.module===target.module));
 check("unchanged_all59_source_object_providers",fp(B("accepted_imports.json")).sha256===oldPins.files["accepted_imports.json"]);
 check("source_graph60_97_5",graph.accepted_inputs===59&&graph.new_modules===1&&graph.endpoints===1&&graph.native_stages===3&&graph.total_nodes===60&&Object.keys(graph.graph).length===60&&graph.project_edges===97&&graph.standard_edges===5);
 const reach=new Set();function visit(n){if(n==="Std"||n==="Init"||reach.has(n))return;if(!Object.hasOwn(graph.graph,n))throw Error("Unbound project import "+n);reach.add(n);graph.graph[n].forEach(visit);}visit(target.module);
 check("all60_nodes_reachable",reach.size===60&&eq([...reach].sort(),Object.keys(graph.graph).sort()));
 const edges=Object.values(graph.graph).flat();check("actual_edge_counts",edges.filter(x=>x!=="Std"&&x!=="Init").length===97&&edges.filter(x=>x==="Std"||x==="Init").length===5);
 check("target_import_is_admitted_supplier",eq(graph.target_graph[target.module],target.source_imports)&&target.source_imports.every(m=>manifest.imports.some(r=>r.module===m))&&target.source_imports.length===1);

 const projection=J("CURRENT_PROJECTION_CONTRACT.json"),priorProjection=J(history+"CURRENT_PROJECTION_CONTRACT.json"),contract=J("CURRENT_ORIGINAL_INPUT_CONTRACT.json");
 check("exact_nine_member_paths",projection.expected_paths.length===9&&eq(projection.expected_paths.slice().sort(),priorProjection.expected_paths.slice().sort())&&eq(projection.expected_paths.slice().sort(),contract.exact_unchanged_interface.expected_paths.slice().sort()));
 check("unchanged_transport_bounds",projection.raw_total_bound===16777216&&projection.compressed_total_bound===4194304&&projection.chunk_bytes===24576&&projection.projection_schema==="p196-evidence-gzip-base64-v1");
 check("projection_exact_current_source_audit",projection.source.bytes===99899&&projection.source.sha256===target.source_sha256&&projection.audit.bytes===13914&&projection.audit.sha256===target.audit_sha256);
 check("projection_sealed_artifact_preserved",projection.projection_after_sealed_original_zip===true&&projection.original_archive_unmodified===true&&projection.projection_failure_preserves_artifact===true&&work.includes("Projection failure never changes the sealed artifact or native acceptance.")&&work.includes("if: always()"));
 check("strict_original_absence_qualification",work.includes("'all_expected_members_present':not missing")&&work.includes("'projected_partial_objects_are_not_accepted':True")&&work.includes("'native_acceptance_claimed':False"));
 check("current_run_and_object_unknown",projection.run_id===null&&projection.job_id===null&&projection.head===null&&projection.object.sha256===null&&contract.new_route.actual_run===null&&contract.new_route.actual_head===null&&contract.new_route.actual_object===null&&contract.new_route.actual_admission===null);
 check("no_export_native_or_provider_action",work.includes("'native_proof_processes':0")&&work.includes("'extractor_network_requests':0")&&work.includes("'original_provider_acquisition_requests':0"));
 check("unchanged_upload_label",work.includes("f86-eighteenth-case-exclusion-${{ github.run_id }}-${{ github.run_attempt }}"));
 check("strict_warnings_same_object",code.includes('"-DwarningAsError=true"')&&code.includes('"-DautoImplicit=false"')&&code.includes('"Same-object replay identity changed"')&&code.includes('"Same-object imported audit identity changed"'));
 check("trace_and_key_absent",code.includes('"trace_sha256": None, "canonical_replay_key": None'));
 const boundary=J("NATIVE_BOUNDARY.json");
 check("only59_restore_and_three_new_stages",boundary.accepted_inputs_restore_only===59&&boundary.accepted_proof_compilation===0&&boundary.accepted_replay===0&&boundary.process_cap===3&&eq(boundary.ordered_stages,["compile","official_replay","imported_audit"]));
 check("unmeasured_runtime_preserved",boundary.measured_runtime_improvement===null&&boundary.observed_hotspot===null&&root.measured_runtime_improvement===null&&root.observed_hotspot===null);
 const obs=J("SCALAR_AUTHOR_OBSERVATIONS.json"),error=J(obs.failure_record);
 check("author_path_selector_failure_preserved",error.status==="THROWN_AUTHOR_DATA_ADAPTER_ERROR"&&error.message==="Error: duplicate path ACTUAL_NATIVE_CLAIM.json"&&error.unique_original_paths===4089&&obs.current_unique_original_paths===4106&&obs.checker_unchanged===true);
 check("author_physical_bodies_unchanged",obs.source_unchanged===true&&obs.controller_unchanged===true&&obs.workflow_unchanged===true&&obs.resources_unchanged===true&&error.no_candidate_published_with_this_metadata===true);
 check("preserved_error_checker_exact",B("history/prepublication_baseline_row_selector/SCALAR_DATA_CHECKER.js")===B("SCALAR_DATA_CHECKER.js"));
 const author=JSON.parse(author_report_text),seal=J("SCALAR_FINAL_MAP_SEAL.json"),final=J("FINAL_STATUS.json");
 check("exact660_author_reproduction",author_report_text===B("SCALAR_DATA_CHECKS.json")&&author.check_count===660&&author.failed===0&&author.records.length===660&&author.records.every(r=>r.pass===true));
 check("eight_final_seal_records",seal.check_count===8&&seal.failed===0&&seal.records.length===8&&seal.records.every(r=>r.pass===true)&&eq(id(fp(author_report_text)),id(seal.author_report)));
 check("sealed_whole_body_map",eq(id(fp(B("SCALAR_FILE_BINDINGS.json"))),id(seal.immutable_body_map))&&seal.complete_current_file_count===4478);
 check("historical_suites_not_rerun",author.historical_suites_reexecuted===false&&seal.historical_suites_reexecuted===false&&final.historical_suites_reexecuted===false);
 check("final_disabled_current_boundary",final.status==="COMPLETE_DISABLED_SCALAR_PROJECTION59_GATE_PENDING_INDEPENDENT_CONTROLS"&&final.enabled===false&&final.current_independent_controls===null&&final.current_native_acceptance===null&&final.current_head===null&&final.current_run===null&&final.current_object===null);
 const failed=records.filter(r=>!r.pass).length;
 return {schema:1,status:failed?"FAIL_BOUNDED_SCALAR_PROJECTION59_CURRENT_CONTROLS":"PASS_BOUNDED_SCALAR_PROJECTION59_CURRENT_CONTROLS",check_count:records.length,failed,records,candidate:git.raw.sha,phase:"INACTIVE_CURRENT_CONTROL_REVIEW",scope,author_current_checks_reproduced:660,final_map_checks:8,historical_source_and_control_suites_reexecuted:false,controller_helper_AST_Lean_model_execution:0,original_endpoint_requests:0,native_acceptance:null};
}
