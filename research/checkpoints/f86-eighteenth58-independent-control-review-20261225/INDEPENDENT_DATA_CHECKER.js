function verifyIndependentEighteenth58(input,H) {
  const {files:f,rows,evidence:e}=input, checks=[], failed=[];
  const j=n=>JSON.parse(f[n]), same=(a,b)=>H.canon(a)===H.canon(b), fp=s=>H.fingerprint(s);
  const ok=(id,pass)=>{checks.push({id,passed:!!pass});if(!pass)failed.push(id);};
  const shape=r=>({path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
  const by=new Map(rows.map(r=>[r.path,r])), raw=new Map(e.packet_tree.tree.map(r=>[r.path,r]));
  const p=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),recipe=j("CURRENT_DATA_INPUT_RECIPE.json");
  const scope={accepted_inputs:58,new_modules:1,new_endpoints:1,native_stages:3};
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  ok("actual_candidate_and_sole_parent",e.commit.sha==="82e0c7377e22304b75f1dc5cc4d20002a8c007aa"&&e.commit.tree.sha==="5c966066dc898305327f7a1a02dcd5ba3470a983"&&same(e.commit.parents.map(x=>x.sha),["0f32ab131b518f11bf59259205b5386d21017705"]));
  ok("actual_complete_packet",e.packet_tree.sha==="542c26027548995f38d8140dc357ff3d87e8ca4c"&&e.packet_tree.truncated===false&&e.packet_tree.tree.length===4066&&rows.length===3369&&by.size===3369);
  const computed=H.buildGitTree(rows,H);
  ok("reconstructed_complete_packet",computed.sha===e.packet_tree.sha&&computed.blob_count===3369&&computed.tree_count===698);
  for(const r of rows){const a=raw.get(r.path);ok("actual_leaf:"+r.path,!!a&&a.type==="blob"&&a.mode===r.mode&&r.mode==="100644"&&a.size===r.bytes&&a.sha===r.git_blob_sha1&&/^[0-9a-f]{64}$/.test(r.sha256)&&(r.path==="gate_pins.json"?fp(f[r.path]).sha256===r.sha256:p.files[r.path]===r.sha256));}
  for(const t of computed.trees){if(t.path==="")continue;const a=raw.get(t.path);ok("actual_subtree:"+t.path,!!a&&a.type==="tree"&&a.mode==="040000"&&a.sha===t.sha);}
  const children=["research","checkpoints","f86-eighteenth-carry-modulo-native-20261225"];
  for(let i=0;i<3;i++){const b=e.ancestors["before:"+i],a=e.ancestors["after:"+i],child=children[i],other=x=>x.tree.filter(r=>r.path!==child).map(r=>({path:r.path,type:r.type,sha:r.sha,mode:r.mode}));
    ok("outside_packet_unchanged:"+i,same(other(b),other(a)));
    ok("raw_ancestor_hashes:"+i,H.hashEntries(b.tree,H)===b.sha&&H.hashEntries(a.tree,H)===a.sha);
    const n=a.tree.find(x=>x.path===child);ok("current_path_spine:"+i,n&&n.type==="tree"&&n.sha===(i===2?e.packet_tree.sha:e.ancestors["after:"+(i+1)].sha));}
  ok("recipe_complete_order",recipe.paths.length===83&&same(Object.keys(f),recipe.paths));
  for(const [name,body] of Object.entries(f)){const r=by.get(name),a=fp(body);ok("whole_current_text:"+name,!!r&&same(a,{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));}
  ok("complete_current_maps",Object.keys(p.files).length===3368&&req.current_file_count===3369&&req.pin_count===3368&&req.immutable_approval_count===3367&&same(Object.keys(p.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  ok("disabled_exact_scope_limits",p.enabled===false&&same(p.new_scope,scope)&&same(req.approved_scope,scope)&&same(p.limits,limits)&&same(req.limits,limits));
  ok("pending_review_is_not_approval",j("INDEPENDENT_CONTROL_REVIEW.json").approval_prefilled===false&&j("INDEPENDENT_CONTROL_REVIEW.json").native_execution_approved===false&&j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_EIGHTEENTH_CARRY_MODULO58_SOURCE_CONTROL_REVIEW_INACTIVE");
  const base=j("original57/gate_pins.json"),prior=j("original57/INDEPENDENT_CONTROL_REVIEW.json");
  ok("genuine_actual57_control_authority",fp(f["original57/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="79321cdbfb498a4140952837ae6de3775ad7fa6195e7338676f80a022a32c5fc"&&fp(f["original57/gate_pins.json"]).sha256==="15525c6727f92e969bd4073afa30e6366d6d176909bfb22f402572a6b2258f97"&&base.enabled===true&&prior.status==="PASS_SEVENTEENTH_CARRY_MODULO57_SOURCE_CONTROL_REVIEW_INACTIVE");
  ok("baseline3115_boundary",e.baseline_rows.length===3115&&rows.filter(r=>r.path.startsWith("original57/")).length===3115&&same(prior.approved_immutable_input_sha256,Object.fromEntries(Object.entries(base.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  for(const r of e.baseline_rows){const a=by.get("original57/"+r.path);ok("preserved_actual57:"+r.path,!!a&&same(shape(a),{...shape(r),path:"original57/"+r.path}));}
  const reused=j("REUSED_GIT_BINDINGS.json");
  for(const g of reused.grafts){const a=rows.filter(r=>r.path.startsWith(g.prefix+"/")).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));ok("whole_graft_identity:"+g.prefix,a.length===g.file_count&&H.buildGitTree(a,H).sha===g.packet_tree);}
  ok("runtime_and_helpers_reused",same(base.runtime,p.runtime)&&same(base.limits,p.limits)&&["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"].every(n=>by.get(n).sha256===by.get("original57/"+n).sha256&&by.get(n).git_blob_sha1===by.get("original57/"+n).git_blob_sha1));

  const a=j("carry57_admission/ROOT_NATIVE_ACCEPTANCE.json"),or=j("carry57_original_review/INDEPENDENT_ORIGINAL_DATA_REVIEW.json"),ad=j("CARRY57_ADMISSION_BINDING.json");
  ok("genuine_admission_exact_body",fp(f["carry57_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="1dfc62a00e8232cce4e87e4effbcb73f5c8229a386383b5f3f66d8d25128c793"&&ad.admission.commit==="2b87e5f6ae0bf995a6d8a9b14704b3c1905f4fe3"&&a.status==="ROOT_ACCEPTED_EXACT_SEVENTEENTH_CARRY_MODULO_NATIVE_ORIGINAL"&&a.native_acceptance===true);
  ok("actual_top_level_schema_preserved",!Object.hasOwn(a,"targets")&&!Object.hasOwn(a,"accepted_modules")&&same(a.scope,{accepted_inputs_before:57,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:58,native_stages:3})&&Number.isInteger(a.additional_public_premises)&&a.additional_public_premises===0&&same(a.endpoint_axioms,["propext","Classical.choice","Quot.sound"]));
  ok("genuine_original_review_exact",fp(f["carry57_original_review/INDEPENDENT_ORIGINAL_DATA_REVIEW.json"]).sha256==="20c35d8872efb02d7b0856676d4a76702a8a9954ea8851cf0fdd6a94892455b1"&&or.status==="PASS_INDEPENDENT_CARRY57_ORIGINAL_DATA_REVIEW"&&or.native_acceptance===false&&a.current_original_review.commit==="b5377634da711ecc2c0352e1da130197612be2e9"&&a.independent_actual_original_checks===11732&&a.root_reexecuted_independent_suite===false);
  ok("exact_actual_supplier_run",a.actual.head==="c1dd95fffe34772d1f828214bc0cd7a3fc4dd1e3"&&a.actual.run_id===52057842690&&a.actual.job_id===160963694670&&a.actual.attempt===1&&same(a.actual,or.actual)&&same(a.actual,ad.original_run));
  ok("original_custody_qualification",ad.carrier.complete_original_archive_acquired===false&&ad.carrier.selected_original_projection_authenticated===true&&ad.carrier.LOG===1&&ad.carrier.ART===0&&ad.carrier.reported_inner_digest_independently_recomputed===false&&a.actual.artifact.whole_archive_verified===false);
  const manifest=j("accepted_imports.json"),old=j("original57/accepted_imports.json"),accepted=manifest.imports.at(-1),target=p.targets[0],module=target.module;
  ok("exact_57_plus_one",old.imports.length===57&&manifest.imports.length===58&&same(manifest.imports.slice(0,57),old.imports)&&accepted.module===a.source.module&&same(accepted.imports,[old.imports.at(-1).module]));
  for(const key of Object.keys(old)){if(["imports","accepted_roots","authority"].includes(key))continue;ok("old_manifest_field:"+key,same(manifest[key],old[key]));}
  ok("accepted_roots_extension",same(manifest.accepted_roots,[...old.accepted_roots,accepted.module]));
  for(const role of ["source","object"]){const expected=role==="source"?a.source:a.new_object,v=accepted[role],prefix="research/checkpoints/f86-seventeenth-carry57-compact-original-intake-20261225/";
    const local="carry57_custody/"+v.path.slice(prefix.length),r=by.get(local);
    ok("exact_provider_descriptor:"+role,v.kind==="repository_file"&&v.repository==="taco-jpg/p196-algorithm"&&v.commit==="29a468da9a1fa129d831930dfb866ca39b7ae0a7"&&v.path.startsWith(prefix+"selected_originals/")&&v.bytes===expected.bytes&&v.sha256===expected.sha256&&v.git_blob_sha1===expected.git_blob_sha1&&v.git_blob===v.git_blob_sha1&&v.mode==="100644");
    ok("raw_and_permission_modes:"+role,v.original_zip_mode_raw===33188&&v.original_permission_mode===420&&v.original_zip_mode===420);
    ok("provider_exact_saved_Git_leaf:"+role,!!r&&r.bytes===v.bytes&&r.sha256===v.sha256&&r.git_blob_sha1===v.git_blob_sha1&&r.mode===v.mode);
  }
  ok("full_genuine_receipt_not_normalized",same(accepted.original_acceptance.original_root_receipt,a)&&accepted.original_acceptance.commit===ad.admission.commit&&accepted.original_acceptance.receipt.sha256===fp(f["carry57_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256);
  const supplier=j("ACCEPTED_SUPPLIER_FULL_TYPES.json");
  ok("supplier_original17_14_five",a.original_binders===17&&a.original_premises===14&&a.conclusion_implications===5&&accepted.original_acceptance.complete_source_type===a.complete_source_type&&accepted.original_acceptance.complete_literal_audit_type===a.complete_literal_audit_type);
  const handoff=j("ACCEPTED58_HANDOFF.json"),resolution=j("DEPENDENCY_ADMISSION_RESOLUTION.json");
  ok("restore_only_current_handoff",handoff.status==="GENUINE_ACCEPTED58_RESTORE_ONLY"&&handoff.accepted_input_count===58&&handoff.all_original_accepted_stages_restore_only===true&&handoff.new_consumers_accepted===false&&handoff.accepted58_manifest_sha256===fp(f["accepted_imports.json"]).sha256&&handoff.source_mode_after_restoration===292&&handoff.object_mode_after_restoration===292);
  const graph=j("EXACT_SOURCE_CLOSURE.json"),og=j("carry57_admission/ADMITTED_SOURCE_GRAPH.json"),seen=new Set();let edges=0,std=0;
  const visit=n=>{if(seen.has(n))return;seen.add(n);for(const d of graph.graph[n])if(d!=="Std")visit(d);};
  visit(module);for(const [n,deps] of Object.entries(graph.graph))for(const d of deps){if(d==="Std")std++;else{edges++;ok("closed_import:"+n+"->"+d,Object.hasOwn(graph.graph,d));}}
  ok("exact_reachable59_96_5",seen.size===59&&Object.keys(graph.graph).length===59&&edges===96&&std===5&&graph.total_nodes===59&&same(graph.accepted_graph,og.graph)&&og.nodes===58&&og.reachable_nodes===58&&og.unreachable.length===0);
  ok("new_target_only_and_available",p.targets.length===1&&!manifest.imports.some(r=>r.module===module)&&same(target.source_imports,[accepted.module])&&same(graph.target_graph,{[module]:[accepted.module]}));
  const ep=j("ENDPOINTS.json").endpoints[0],sr=j("eighteenth_source_review/INDEPENDENT_SOURCE_REVIEW.json"),sa=j("eighteenth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),authority=p.source_authorities[module];
  ok("exact_source_authority",authority.candidate_commit==="725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad"&&authority.review_commit==="162e23ed71123373490e8d21679669442ff24fcc"&&fp(f[authority.file]).sha256==="4ee1a7ae794133f712dd4be88179f4bc58788bcdd7fd2aee36a63885660f60b4"&&sr.status==="PASS_UNCOMPILED"&&sr.static_verification.check_count===392&&sr.static_verification.failed===0);
  const st=f[target.source_file].split("theorem "+ep.endpoint.split(".").pop())[1].split(" := by")[0],at=f[target.audit_file].split("\nexample")[1].split(" :=")[0];
  ok("entire_source_and_literal_types",st===ep.literal_type&&st===sr.complete_source_type&&st===sr.full_type&&at===ep.audit_literal_type&&at===sr.complete_literal_audit_type&&at===sr.full_literal_type&&st.startsWith(ep.public_telescope)&&at.startsWith(ep.public_telescope));
  ok("full_original17_14_five_target",ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5&&ep.additional_public_premises===0&&sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5&&same(sr.additional_public_premises,[]));
  ok("source_native_pending_current_admission_separate",sr.native_acceptance===null&&sr.new_object===null&&sa.native_acceptance===false&&sa.current_source_context.supplier_native_accepted===false&&resolution.historical_source_freeze_labels_unchanged===true&&resolution.supplier_native_accepted_now===true&&resolution.current_target_native_acceptance===null&&resolution.current_accepted_input_count===58);
  const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
  ok("exact_frozen_root64_f1_claim",same(claim,{taskId:"p196-r64-eighteenth-carry-modulo-native-58-1-1",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798348478776,status:"active",resultEventId:null,updatedAt:1798347578776})&&p.native_task_fence===1&&same(req.current_claim,claim));
  ok("live_claim_not_inferred_from_issuance",j("ACTUAL_NATIVE_CLAIM.json").snapshot_is_not_a_live_lease_claim===true&&j("CURRENT_STATUS.json").root_owns_live_authority_activation_intake===true);

  ok("authority_extension_only",same(manifest.authority,{...old.authority,current_extension:"seventeenth_extension_authority",historical57_authority_unchanged:true})&&manifest.seventeenth_extension_authority.admission_commit===ad.admission.commit&&manifest.seventeenth_extension_authority.original57_manifest_sha256===fp(f["original57/accepted_imports.json"]).sha256);
  function invert(file,before,after,count,literal){const d=j(file);ok("inverse_group_count:"+file,d.groups.length===count);let text=before;
    for(const g of d.groups){ok("forward_occurrence:"+file+":"+g.id,text.split(g.before).length-1===(literal?g.occurrences:1));text=text.split(g.before).join(g.after);}
    ok("forward_whole:"+file,text===after);
    for(const g of [...d.groups].reverse()){ok("reverse_occurrence:"+file+":"+g.id,text.split(g.after).length-1===(literal?g.occurrences:1));text=text.split(g.after).join(g.before);}
    ok("reverse_whole:"+file,text===before);}
  invert("CONTROLLER_DELTA.json",f["original57/run_gate.py"],f["run_gate.py"],7,false);
  invert("WORKFLOW_DELTA.json",f["original57/WORKFLOW.yml"],f["WORKFLOW.yml"],8,true);
  const configs=j("CONFIG_DELTA.json");ok("ten_complete_config_deltas",configs.groups.length===10);
  for(const [i,g] of configs.groups.entries())ok("complete_config_inverse:"+i,f[g.before_file]===g.before&&f[g.after_file]===g.after&&same(fp(g.before),g.before_identity)&&same(fp(g.after),g.after_identity));
  const bp={...base},cp={...p};delete bp.files;delete cp.files;
  ok("complete_pin_projection",same(bp,j("CONFIG_PIN_PROJECTION_DELTA.json").before)&&same(cp,j("CONFIG_PIN_PROJECTION_DELTA.json").after));
  const correction=j("SCHEMA_STAGE_COUNT_CORRECTION.json"),afterSchema=j("ACTUAL_ADMISSION_SCHEMA_DELTA.json"),beforeSchema=JSON.parse(e.early_schema_text),rewound=JSON.parse(JSON.stringify(afterSchema));rewound.actual_schema.stages=correction.before;
  ok("single_prose_correction_exact",correction.preserved_commit==="0f32ab131b518f11bf59259205b5386d21017705"&&correction.before==="Exact10-field projection of each original stage"&&correction.after==="Exact nine-field projection of each original stage"&&same(rewound,beforeSchema)&&afterSchema.actual_schema.stages===correction.after&&correction.source_audit_controller_workflow_changes===0);
  for(const [name,id] of Object.entries(e.early_file_identities)){if(name==="ACTUAL_ADMISSION_SCHEMA_DELTA.json")continue;ok("unchanged_early_actual_code_body:"+name,same(fp(f[name]),id));}
  const controller=f["run_gate.py"],workflow=f["WORKFLOW.yml"],native=controller.slice(controller.indexOf("        def stage("),controller.indexOf('        need(len(record["targets"])'));
  ok("unchanged_native3921",fp(native).bytes===3921&&fp(native).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  ok("exact_current_executables",fp(controller).sha256==="c854147655fc5d6820138e2fff82105bb6092d582fe487cf245de29343ced50c"&&fp(workflow).sha256==="7054bca8d4314bd1aa872493810f0debf72ddd0fb2a3b648553633e7bd17a6f2");
  const codeLine=controller.split("\n").find(x=>x.startsWith("CODE = ")),codeNames=[...codeLine.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  ok("exact_nine_current_code_keys",same(codeNames,req.code_files)&&req.code_files.length===9&&same(req.approved_code_sha256,Object.fromEntries(codeNames.map(n=>[n,p.files[n]]))));
  for(const n of codeNames)ok("current_code_identity:"+n,by.get(n).sha256===req.approved_code_sha256[n]);
  ok("strict_frozen_f1_control_matching",controller.includes("NATIVE_FENCE = 1\n")&&controller.includes('claim["fence"] == NATIVE_FENCE')&&controller.includes('pins["native_task_fence"] == NATIVE_FENCE')&&controller.includes('claim["expiresAt"]-claim["updatedAt"] == 900000'));
  ok("actual_admission_numeric_guard",controller.includes('type(acceptance["additional_public_premises"]) is int')&&controller.includes('acceptance["additional_public_premises"] == 0'));
  ok("review_requires_all_current_maps",controller.includes('review.get("approved_immutable_input_sha256") == immutable')&&controller.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}')&&controller.includes('review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]')&&controller.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED58_HANDOFF.json"]'));
  ok("exact_review_descriptor_and_closure",same(p.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&same(p.closure,{file:"accepted_imports.json",sha256:fp(f["accepted_imports.json"]).sha256,expected_import_count:58}));
  ok("first_owned_push_only",controller.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&controller.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&controller.includes('os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH'));
  const proj=j("transport/EXPECTED_PROJECTION.json"),pd=j("PROJECTION_INPUT_SCHEMA_DELTA.json"),tb=j("COMPACT_TRANSPORT_CURRENT_BINDING.json");
  ok("complete_fixed_projection_inverse",pd.whole_before===f["original57/transport/EXPECTED_PROJECTION.json"]&&pd.whole_after===f["transport/EXPECTED_PROJECTION.json"]&&same(pd.current_schema,proj)&&same(pd.historical_schema,j(pd.historical_fixed_schema_file)));
  ok("nine_exact_current_projection_paths",proj.paths.length===9&&new Set(proj.paths).size===9&&proj.paths.every(n=>n.startsWith("r64-eighteenth-carry-modulo-"))&&proj.paths.filter(n=>n.endsWith(".olean")).length===1);
  ok("projection_binds_exact_new_source_audit_only",Object.keys(proj.bindings).length===2&&Object.entries(proj.bindings).every(([path,b])=>workflow.includes(path)&&workflow.includes(b.sha256))&&Object.values(proj.bindings).some(b=>b.bytes===target.source_bytes&&b.sha256===target.source_sha256)&&Object.values(proj.bindings).some(b=>b.bytes===target.audit_bytes&&b.sha256===target.audit_sha256)&&tb.new_target_object_identity===null);
  ok("unchanged_transport_algorithm_and_bounds",fp(f["transport/COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&proj.raw_bound===16777216&&proj.compressed_bound===4194304&&proj.chunk_bound===24576&&tb.sealed_archive_precedes_projection===true&&tb.provider_original_fallback_preserved===true);
  ok("qualified_component_not_relabelled",tb.genuine_component_review==="35b8b267690f05310257dc3137651d62c3e276fb"&&tb.component_status==="PASS_COMPACT_ORIGINAL_DECODER_INDEPENDENT_DATA_REVIEW_QUALIFIED"&&tb.qualification.includes("Undersubscribed")&&pd.historical_input_schema_not_relabelled===true);
  ok("historical_suites_not_reexecuted",j("AUTHOR_ROLE_AND_HISTORY.json").historical_author316_report_reexecuted===false&&j("AUTHOR_ROLE_AND_HISTORY.json").historical_original11732_report_reexecuted===false);
  for(const [name,want] of Object.entries({early:83,preparation:63,actual_code:74,admission:41})){const r=e.prior_assessment_summaries[name];ok("retained_assessment:"+name,r.check_count===want&&r.failed===0&&r.rerun_in_final_review===false);}
  ok("author6863_exact_reproduction",e.author_reproduction.check_count===6863&&e.author_reproduction.failed===0&&e.author_reproduction.byte_identity_pass===true&&e.author_reproduction.produced_identity.sha256==="052107c7cfb328e33a9d7fc15a114c006ad78977863315f4123ca46679b11f88");
  ok("whole_readback_joins_same_candidate",e.author_readback.candidate.commit===e.commit.sha&&e.author_readback.candidate.packet_tree===e.packet_tree.sha&&e.author_readback.actual_tree.leaf_rows===3369&&e.author_readback.coverage_partition_exact===true);
  ok("sidecar_sole_parent_and_exact_three_additions",same(e.sidecar_commit.parents.map(x=>x.sha),[e.commit.sha])&&e.sidecar_commit.sha==="2548b84ec41c4976bfee0c5ea9f3e1ecbff9c91e"&&e.sidecar_delta.files.length===3&&e.sidecar_delta.files.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/f86-eighteenth-carry-modulo-native-readback-20261225/")));
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_EIGHTEENTH58_CURRENT_CONTROL_DATA":"PASS_INDEPENDENT_EIGHTEENTH58_CURRENT_CONTROL_DATA",candidate_commit:e.commit.sha,scope,check_count:checks.length,failed:failed.length,failures:failed,checks,execution:"Pure Cloud JavaScript DATA; no controller, helper, Lean, model, original endpoint or ref execution",historical_full_suites_reexecuted:false};
}
