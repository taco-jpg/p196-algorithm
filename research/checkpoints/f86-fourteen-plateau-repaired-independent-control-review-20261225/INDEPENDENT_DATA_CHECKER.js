"use strict";
/* Independent DATA-only review. No candidate Python, Lean, process, network or filesystem execution. */
function verifyFourteen49Independent(input,H,buildGitTree,hashEntries){
 const {files:f,tree,evidence:e,sidecar,authorReceipt,binaryReceipt}=input;
 const checks=[], check=(id,passed)=>checks.push({check:id,passed:!!passed});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const equal=(a,b)=>canon(a)===canon(b), j=p=>JSON.parse(f[p]), fp=s=>H.fingerprint(s), pick=(o,keys)=>Object.fromEntries(keys.map(k=>[k,o[k]]));
 const P=j("gate_pins.json"), BP=j("original48/gate_pins.json"), R=j("CONTROL_REVIEW_REQUIREMENTS.json");
 const rows=tree.tree.filter(r=>r.type==="blob").map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha,sha256:r.path==="gate_pins.json"?fp(f["gate_pins.json"]).sha256:P.files[r.path]}));
 const by=new Map(rows.map(r=>[r.path,r])), required=j("AUTHOR_DATA_INPUT_RECIPE.json");
 check("actual_recursive_tree_untruncated",tree.truncated===false&&tree.sha==="9a26f81c8c71a217431c1a723fcc3333eaf95c46"&&tree.tree.length===2520&&rows.length===2062&&by.size===2062);
 const built=buildGitTree(rows,H);
 check("independently_reconstructed_packet",built.sha===tree.sha&&built.blob_count===2062&&built.tree_count===459);
 for(const t of built.trees) if(t.path)check("actual_subtree:"+t.path,tree.tree.some(r=>r.type==="tree"&&r.path===t.path&&r.sha===t.sha&&r.mode==="040000"));
 for(const r of rows)check("safe_actual_blob:"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256)&&!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.split("/").some(p=>["","..","."].includes(p))&&!r.path.includes("TRANSFER_PRIVATE.json"));
 const cc=e.candidate_raw_commit,early=e.early_raw_commit,srraw=e.source_review_raw_commit;
 check("actual_candidate_identity",cc.sha==="67c90f7541ced8015e1b7f919cd4e6daee675be9"&&cc.tree.sha==="b1399133b7de0696b9781854bd1b169146de3b1a"&&equal(cc.parents.map(x=>x.sha),["b7b5f04afb78113c94eb885140133be2bb86f459"]));
 check("actual_early_and_source_ancestry",early.sha===cc.parents[0].sha&&equal(early.parents.map(x=>x.sha),["c840d53f89c33f012649545d4534907fc8390eb2"])&&srraw.sha===early.parents[0].sha);
 const rt=e.candidate_root_tree,rs=e.candidate_research_tree,cp=e.candidate_checkpoints_tree;
 check("root_to_packet_links",rt.sha===cc.tree.sha&&rt.tree.find(x=>x.path==="research").sha===rs.sha&&rs.tree.find(x=>x.path==="checkpoints").sha===cp.sha&&cp.tree.find(x=>x.path==="f86-fourteen-plateau-repaired-native-20261225").sha===tree.sha);
 const cpOld=hashEntries(cp.tree.filter(x=>x.path!=="f86-fourteen-plateau-repaired-native-20261225"),H);
 const rsOld=hashEntries(rs.tree.map(x=>x.path==="checkpoints"?{...x,sha:cpOld}:x),H);
 const rtOld=hashEntries(rt.tree.map(x=>x.path==="research"?{...x,sha:rsOld}:x),H);
 check("only_new_packet_outside_tree_inverse",rtOld===srraw.tree.sha&&rtOld==="43c73b2b79202efa48caee89a2aaaee75e65e3c2");
 const normal=e.current_normal_commit,delta=normal.files;
 check("actual_final_child_exact_28_paths",normal.sha===cc.sha&&delta.length===28&&delta.filter(x=>x.status==="added").length===27&&delta.filter(x=>x.status==="modified").length===1&&delta.every(x=>x.filename.startsWith("research/checkpoints/f86-fourteen-plateau-repaired-native-20261225/")));
 for(const d of delta){const path=d.filename.split("research/checkpoints/f86-fourteen-plateau-repaired-native-20261225/")[1];check("actual_final_delta:"+path,by.has(path)&&by.get(path).git_blob_sha1===d.sha);}
 const wholePaths=Object.entries(required.inputs).filter(([,v])=>Array.isArray(v.paths)).flatMap(([,v])=>v.paths.map(p=>(v.prefix||"")+p));
 check("whole_text_inventory104",wholePaths.length===104&&new Set(wholePaths).size===104&&equal(Object.keys(f).sort(),wholePaths.sort()));
 for(const path of wholePaths){const a=fp(f[path]),r=by.get(path);check("whole_bytes:"+path,!!r&&equal([a.bytes,a.sha256,a.git_blob_sha1,"100644"],[r.bytes,r.sha256,r.git_blob_sha1,r.mode]));}
 check("pin_census_and_exclusion",Object.keys(P.files).length===2061&&!Object.hasOwn(P.files,"gate_pins.json"));
 for(const r of rows)if(r.path!=="gate_pins.json")check("pin_actual:"+r.path,P.files[r.path]===r.sha256);
 for(const p of["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=j(p);check("self_exclusion:"+p,equal(m.self_exclusions,["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"])&&m.files.length===2059&&new Set(m.files.map(r=>r.path)).size===2059);for(const r of m.files)check("complete_map:"+p+":"+r.path,equal(r,by.get(r.path)));}
 check("body_manifest_exact_duplicate",f["SOURCE_MANIFEST.json"]===f["BODY_BINDINGS.json"]);
 const scope={accepted_inputs:49,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check("inactive_exact_scope_schema",P.enabled===false&&P.schema==="p196-r64-fourteen-plateau-repaired-native-v1"&&equal(P.new_scope,scope)&&equal(P.limits,limits));
 check("required_review_map_and_code",R.required_status==="PASS_FOURTEEN_REPAIRED49_SOURCE_CONTROL_REVIEW_INACTIVE"&&equal(R.scope,scope)&&equal(R.limits,limits)&&equal(R.code_files,["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original48/run_gate.py"])&&R.immutable_approval_count===2060&&R.current_file_count===2062&&R.pin_count===2061&&equal(R.review_descriptor_keys,["file","sha256"]));
 check("honest_pending_review",j("INDEPENDENT_CONTROL_REVIEW.json").current_control_approval===false&&j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_FOURTEEN49_CONTROL_REVIEW"&&equal(P.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp(f["INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
 const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
 check("genuine_historical_fence_one_snapshot",equal(claim,{taskId:"p196-r64-fourteen-plateau-repaired-native-49-1-1",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798306802795,status:"active",resultEventId:null,updatedAt:1798305902795})&&P.native_task_fence===1);
 const baseline=j("BASELINE48_PRESERVATION.json"),oldReview=j("original48/INDEPENDENT_CONTROL_REVIEW.json");
 check("genuine_prior_review_body",fp(f["original48/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="afb67727e49343759ff8141d3b5a04adcf8fdffbdc30ef3c83217f24c8fe5933"&&oldReview.schema===1&&oldReview.status==="PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE"&&oldReview.candidate.commit==="2a352fa623b2a57c1755582ffb25c906f4586c77");
 check("genuine_prior_approval_complete_map",equal(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(BP.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json")))&&equal(oldReview.approved_scope,BP.new_scope)&&equal(oldReview.approved_limits,limits)&&oldReview.approved_workflow_sha256===BP.files["WORKFLOW.yml"]&&oldReview.approved_input_handoff_sha256===BP.files["ACCEPTED48_HANDOFF.json"]);
 check("exact_original_baseline_attachment",e.baseline_raw_commit.sha==="ab01d9af48dc7bd78ec6f6a08adb6edcaa15d8ee"&&e.baseline_raw_commit.tree.sha===e.baseline_root_tree.sha&&e.baseline_root_tree.tree.find(x=>x.path==="research").sha===e.baseline_research_tree.sha&&e.baseline_research_tree.tree.find(x=>x.path==="checkpoints").sha===e.baseline_checkpoints_tree.sha&&e.baseline_checkpoints_tree.tree.find(x=>x.path==="f86-eight17-twelve-fourteen-native-20261225").sha==="c0c0d605429c50b70d093b73cffe4b26f7f9a7b3");
 check("baseline_complete1969_inverse",baseline.files.length===1969&&buildGitTree(baseline.files,H).sha==="c0c0d605429c50b70d093b73cffe4b26f7f9a7b3"&&tree.tree.find(x=>x.path==="original48"&&x.type==="tree").sha==="c0c0d605429c50b70d093b73cffe4b26f7f9a7b3");
 for(const r of baseline.files){const a=by.get(r.current_path),oldSha=r.path==="gate_pins.json"?fp(f["original48/gate_pins.json"]).sha256:BP.files[r.path];check("baseline_unchanged:"+r.path,r.original_path===r.path&&r.current_path==="original48/"+r.path&&oldSha===r.sha256&&!!a&&equal(pick(a,["mode","bytes","sha256","git_blob_sha1"]),pick(r,["mode","bytes","sha256","git_blob_sha1"])));}
 for(const [mapFile,prefix,count,expectedTree]of[["SOURCE_REPAIR_BINDINGS.json","source_repair/",24,"41f648dbefd11f9579932c0820cf3a0f2619a1cc"],["ORIGINAL_SELECTED_CUSTODY_BINDINGS.json","selected_custody/",23,"b3d0ae4fd680b725677e324a6deec22d5a67b58d"]]){const m=j(mapFile);check("complete_graft:"+mapFile,m.files.length===count&&m.packet_tree===expectedTree&&buildGitTree(m.files,H).sha===expectedTree);for(const r of m.files)check("graft_row:"+prefix+r.path,r.current_path===prefix+r.path&&equal(pick(by.get(r.current_path),["mode","bytes","sha256","git_blob_sha1"]),pick(r,["mode","bytes","sha256","git_blob_sha1"])));}

 const sourceReview=j("source_repair/INDEPENDENT_SOURCE_REVIEW.json"),target=P.targets[0],endpoint=j("ENDPOINTS.json").endpoints[0];
 check("current_genuine_source_receipt",fp(f["source_repair/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="b25f6520c9d22c8a667f421a3b411fe71fd8fee54a9a6c32a5e0864eb912cffc"&&sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED"&&sourceReview.candidate.commit==="5a6db092725b1c316a3f1565768217edafe9816e"&&sourceReview.native_acceptance===null&&equal(sourceReview.exact_source_scope,{new_modules:1,endpoints:1}));
 const source=f["source_repair/"+sourceReview.source.file],audit=f["source_repair/"+sourceReview.audit.file],oldSource=f["source_repair/ORIGINAL_FAILED_SOURCE.lean"];
 check("full_current_source_identity",fp(source).bytes===44976&&fp(source).sha256==="49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9"&&fp(source).sha256===target.source_sha256);
 check("full_unchanged_audit_identity",fp(audit).bytes===5893&&fp(audit).sha256==="a9afaf20b088b68bc3b5fd28343c6acc64d53393559658206955b91319fdf3ac"&&fp(audit).sha256===target.audit_sha256);
 check("exact_one_byte_private_binder_inverse",source.split("(_hl : l ≤ 1)").length===2&&source.replace("(_hl : l ≤ 1)","(hl : l ≤ 1)")===oldSource&&fp(source).bytes===fp(oldSource).bytes+1);
 const marker="theorem "+sourceReview.endpoint.split(".").at(-1),st=source.split(marker)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
 check("full_literal_type_and_initial_newline",st===sourceReview.complete_source_type&&at===sourceReview.complete_literal_audit_type&&st===endpoint.literal_type&&at===endpoint.audit_literal_type&&st.startsWith("\n")&&at.startsWith("\n"));
 check("full_original_telescope17_14_five",sourceReview.original_binders===17&&sourceReview.original_premises===14&&sourceReview.conclusion_implications===5&&endpoint.public_telescope===sourceReview.public_telescope&&st.startsWith(sourceReview.public_telescope)&&at.startsWith(sourceReview.public_telescope)&&(sourceReview.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(sourceReview.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&endpoint.literal_support.length===12);
 const oldEp=j("source_repair/ENDPOINTS.json").endpoints[0],resolution=j("DEPENDENCY_ADMISSION_RESOLUTION.json");
 check("historical_pending_metadata_not_rewritten",equal(endpoint,{...oldEp,source_sha256:target.source_sha256})&&oldEp.source_sha256==="9d1f4096e19c3becc482f2dc002f88d04072768d4b98e3b16f5b68c7dd4a1bd0"&&resolution.historical_source_freeze_labels_unchanged===true);
 const A=j("ROOT_NATIVE_ACCEPTANCE.json"),component=j("TWELVE_ACCEPTED_COMPONENT.json"),row=component.row,M=j("accepted_imports.json"),oldM=j("original48/accepted_imports.json"),C=j("EXACT_SOURCE_CLOSURE.json");
 const qprefix="selected_custody/selected_originals/r64-eight17-twelve-fourteen-native/",run=j(qprefix+"evidence/run.json"),ad=A.targets[0],name=ad.module,rel=name.replaceAll(".","/");
 check("root_admission_authenticated",fp(f["ROOT_NATIVE_ACCEPTANCE.json"]).bytes===21505&&fp(f["ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="3c1870bae0b97d1065e13b2f16b43ab055c94184b563a8440775d3081a64e4e1"&&A.schema===1&&A.status==="ACCEPTED_TWELVE_ORIGINAL_THREE_STAGE_PREFIX_FOURTEEN_FAILED_EXCLUDED");
 check("root_admits_only_Twelve_prefix",A.accepted_modules===1&&A.accepted_endpoints===1&&A.accepted_inputs_before===48&&A.branch_closure_count_after===49&&A.global_union_count_claimed===false&&name==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport"&&A.excluded_target.status==="FAILED_COMPILE_NOT_ACCEPTED");
 check("only_repaired_Fourteen_selected",P.targets.length===1&&target.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport"&&target.module!==name&&equal(target.source_imports,[name])&&M.imports.at(-1).module===name);
 check("failed_original_aggregate_preserved",run.status==="failed"&&run.source_commit==="ab01d9af48dc7bd78ec6f6a08adb6edcaa15d8ee"&&run.pins_sha256===fp(f["original48/gate_pins.json"]).sha256&&run.stages.length===4&&run.targets.length===1&&run.native_processes_started===4&&run.native_launch_attempts===4&&run.stages[3].module===target.module&&run.stages[3].stage==="compile"&&run.stages[3].returncode===1);
 check("genuine_original_identity_and_custody_limits",A.original_run.run===51979350587&&A.original_run.job===160711961057&&A.original_run.attempt===1&&A.original_run.head===run.source_commit&&A.original_run.log_attempts===1&&A.original_run.artifact_attempts===0&&A.original_selected_custody.commit==="3bde6312987314ae1910d8633e4a7fa13cd0b4dc"&&A.original_selected_custody.full_archive_custody===false);
 check("accepted_object_exact",equal(pick(ad.object,["bytes","sha256","git_blob_sha1","crc32","mode","original_zip_mode"]),{bytes:4250688,sha256:"c47a336a3830adea8467aa8e8289b799528b65226e0f6f0389e329176115f2e8",git_blob_sha1:"5eaea55f800bba4ebc3738790a33155368232f0e",crc32:"7ab56278",mode:"100644",original_zip_mode:420}));
 const objectPath="selected_custody/"+ad.object.file,objectRow=by.get(objectPath);
 check("saved_object_actual_Git_binding",equal(pick(objectRow,["bytes","sha256","git_blob_sha1","mode"]),pick(ad.object,["bytes","sha256","git_blob_sha1","mode"])));
 check("independent_saved_binary_read",binaryReceipt.status==="PASS_SAVED_GIT_BINARY_DATA_READ"&&equal(pick(binaryReceipt,["bytes","sha256","git_blob_sha1","crc32"]),pick(ad.object,["bytes","sha256","git_blob_sha1","crc32"]))&&binaryReceipt.original_endpoint_requests===0);
 for(let i=0;i<4;i++){const stage=run.stages[i],pc=stage.postcheck,log=f[qprefix+"evidence/"+stage.log];check("original_stage_outcome:"+i,stage.returncode===(i<3?0:1)&&stage.status===(i<3?"passed":"failed")&&fp(log).sha256===stage.log_sha256&&equal(pick(stage,Object.keys(A.exact_native_commands[i])),A.exact_native_commands[i]));check("original_stage48_runtime5151:"+i,pc.status==="passed"&&pc.accepted_import_count===48&&pc.actual_link_count===48&&equal(pc.restored_objects,{status:"passed",count:48})&&equal(pc.failures,[])&&equal(pc.mode_failures,[])&&equal(pc.new_object_hashes,{[rel+".olean"]:ad.object.sha256})&&pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.manifest_sha256===P.runtime.inventory.sha256&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&equal(pc.runtime.missing,[])&&equal(pc.runtime.extra,[])&&equal(pc.runtime.changed,[]));if(i<3)check("accepted_Twelve_only_order:"+i,stage.module===name&&stage.stage===["compile","official_replay","imported_audit"][i]);}
 check("same_Twelve_object_and_allowed_axioms",run.targets[0].object_sha256===ad.object.sha256&&run.targets[0].source_sha256===ad.source_sha256&&run.targets[0].audit_sha256===ad.audit_sha256&&equal(run.targets[0].endpoint_axioms,{[ad.endpoints[0]]:["propext","Classical.choice","Quot.sound"]})&&run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null);
 check("original_Twelve_full_compiled_types",f[qprefix+"lean/"+rel+".lean"].split("theorem "+ad.endpoints[0].split(".").at(-1))[1].split(" := by")[0]===ad.full_public_type&&f[qprefix+"lean/Audits/"+name.split(".").at(-1)+".lean"].split("\nexample")[1].split(" :=")[0]===ad.full_audit_type);
 check("historical_unknowns_and_nulls_preserved",row.original_trace_sha256===null&&row.trace_provider===null&&row.original_provider_replay_key===null&&row.original_canonical_replay_key===null&&row.original_compiler_binary_sha256===null&&row.original_full_std_inventory===null&&A.original_compiler_binary_sha256===null&&A.original_full_std_inventory===null);
 check("exact_admission_component_join",equal(component.root_acceptance,A)&&equal(row.original_acceptance.original_run,A.original_run)&&equal(row.original_acceptance.original_selected_custody,A.original_selected_custody)&&equal(row.original_acceptance.original_target,run.targets[0])&&equal(row.original_acceptance.stages,run.stages.slice(0,3))&&equal(resolution.current_accepted_row,row));
 check("manifest49_append_and_priorproviders",M.imports.length===49&&equal(M.imports.slice(0,48),oldM.imports)&&equal(M.imports[48],row)&&equal(M.providers,oldM.providers)&&equal(M.pending_roots,[])&&equal(M.pending_producers,[])&&equal(M.context_conflicts,[])&&M.old_source_compilations===0&&M.old_replays===0);
 for(let i=0;i<48;i++)check("every_old_provider_record_unchanged:"+i,equal(M.imports[i],oldM.imports[i]));
 for(const role of["source","object"]){const p=row[role],actual=by.get("selected_custody/"+p.path.split("research/checkpoints/f86-twelve-fourteen-original-selected-custody-20261225/")[1]);check("new_Twelve_provider_exact:"+role,p.kind==="repository_file"&&p.repository==="taco-jpg/p196-algorithm"&&p.commit==="3bde6312987314ae1910d8633e4a7fa13cd0b4dc"&&p.original_mode===420&&!!actual&&equal([p.bytes,p.sha256,p.git_blob],[actual.bytes,actual.sha256,actual.git_blob_sha1]));}
 const graph=Object.fromEntries(M.imports.map(r=>[r.module,r.imports])),full={...graph,[target.module]:target.source_imports};
 check("complete_minimal50_86_5_graph",equal(C.graph,full)&&equal(C.accepted_graph,graph)&&equal(C.graph,j("original48/EXACT_SOURCE_CLOSURE.json").graph)&&C.accepted_inputs===49&&C.pending_inputs===0&&C.pending_admission_inputs===0&&C.new_modules===1&&C.endpoints===1&&C.total_nodes===50&&C.project_edges===86&&C.standard_edges===5&&Object.values(full).flat().filter(n=>n.startsWith("P196.")).length===86&&Object.values(full).flat().filter(n=>n==="Std").length===5);
 const seen=new Set(),active=new Set();let closed=true,cycle=false;function visit(n){if(n==="Std")return;if(!full[n]){closed=false;return;}if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const x of full[n])visit(x);active.delete(n);seen.add(n);}visit(target.module);check("all50_reachable_no_cycle_or_unadmitted_import",closed&&!cycle&&seen.size===50&&C.native_acceptance===null&&C.new_object===null);

 for(const [file,deltaFile,n]of[["run_gate.py","CONTROLLER_DELTA.json",7],["WORKFLOW.yml","WORKFLOW_DELTA.json",7]]){const d=j(deltaFile);check("delta_group_count:"+file,d.groups.length===n);let x=f["original48/"+file];for(const g of d.groups){check("forward_occurrences:"+file+":"+g.id,x.split(g.before).length-1===g.occurrences);x=x.split(g.before).join(g.after);}check("whole_forward:"+file,x===f[file]);x=f[file];for(const g of [...d.groups].reverse()){check("inverse_occurrences:"+file+":"+g.id,x.split(g.after).length-1===g.occurrences);x=x.split(g.after).join(g.before);}check("whole_inverse:"+file,x===f["original48/"+file]);}
 const config=j("CONFIG_DELTA.json");check("13_config_groups_only_declared_derivations",config.groups.length===13&&equal(config.excluded_derivations,["files","control_review"]));
 const strip=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!["files","control_review"].includes(k)));let cfg=strip(P);
 for(const g of [...config.groups].reverse()){check("config_inverse:"+g.key,g.after_present?Object.hasOwn(cfg,g.key)&&equal(cfg[g.key],g.after):!Object.hasOwn(cfg,g.key));if(g.before_present)cfg[g.key]=g.before;else delete cfg[g.key];}
 check("entire_nonfile_config_inverse",equal(cfg,strip(BP)));
 const control=f["run_gate.py"],workflow=f["WORKFLOW.yml"],unit=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
 check("unchanged_native3921_bytes",unit(control)===unit(f["original48/run_gate.py"])&&fp(unit(control)).bytes===3921&&fp(unit(control)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 for(const p of["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("unchanged_runtime_helper:"+p,f[p]===f["original48/"+p]);
 const runtime=j("runtime_manifest.json"),runtimeRows=runtime.files;
 check("exact_runtime5145_plus6",runtimeRows.length===5145&&runtimeRows.filter(r=>r.type==="file").length===4672&&runtimeRows.filter(r=>r.type==="directory").length===461&&runtimeRows.filter(r=>r.type==="symlink").length===12&&P.runtime.hydrator_parent_count===6&&P.runtime.actual_runtime_entry_count===5151&&equal(P.runtime,BP.runtime)&&equal(P.limits,BP.limits));
 for(const r of runtimeRows.filter(r=>r.type==="symlink"))check("honest_absent_symlink_mode:"+r.path,!Object.hasOwn(r,"mode"));
 const literalGuards=[
 ["disabled_and_scope",'pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS'],
 ["all_pending_blockers",'pins.get("activation_blockers") == []'],
 ["first_attempt",'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
 ["whole_packet_inventory",'set(files)|{"gate_pins.json"}'],
 ["packet_symlinks_rejected",'not any(p.is_symlink() for p in packet.rglob("*"))'],
 ["full_approval_map",'review.get("approved_immutable_input_sha256") == immutable'],
 ["exact_code_approval",'review.get("approved_code_sha256") == {n:files[n] for n in CODE}'],
 ["full_actual_source_type",'source_review["complete_source_type"] == source_type'],
 ["full_literal_audit_type",'source_review["complete_literal_audit_type"] == audit_type'],
 ["uncompiled_source_honest",'source_review["native_acceptance"] is None'],
 ["one_endpoint_type",'len(endpoints) == 1'],
 ["exact49_restore",'len(intake["modules"]) == 49'],
 ["prior_only_data_boundary",'return baseline.validate_original_authority(prior, prior_pins, helper, restore)'],
 ["restored_root_status",'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'],
 ["mode_failure_status",'if result["mode_failures"]:\n            result["status"] = "failed"'],
 ["runtime_failure_status",'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'],
 ["save_before_failclosed",'record["latest_postcheck"] = result\n        save()\n        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")'],
 ["full_runtime_before_native",'record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)'],
 ["readonly_restored_object_modes",'frozen_modes.update({str(import_root / helper.module_path(n, ".olean")): 0o444 for n in modules})'],
 ["refuse_existing_target",'need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")'],
 ["strict_warning_error",'"-DwarningAsError=true"'],
 ["single_cpu",'"-j1"'],
 ["three_stages",'len(record["targets"]) == 1 and len(record["stages"]) == 3'],
 ["exact_three_launches",'record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3'],
 ["same_replay_object",'need(digest(obj) == same_hash, "Same-object replay identity changed")'],
 ["same_audit_object",'need(digest(obj) == same_hash, "Same-object imported audit identity changed")'],
 ["stop_first_failure",'raise RuntimeError("Actual stage failure: " + label)'],
 ["exception_remains_failed",'record["status"], record["failure"] = "failed", str(exc)']
 ];
 for(const [id,needle]of literalGuards)check("reviewed_execution_guard:"+id,control.includes(needle));
 check("never_calls_old_native_entry",!control.includes("baseline.main(")&&!control.includes("baseline.preflight(")&&!control.includes("baseline.stage("));
 const beforeStage=control.indexOf("        def stage(");check("pre_native_postcheck_precedes_stage",control.indexOf("        postcheck()",control.indexOf("def main"))<beforeStage);
 const workflowGuards=[
 ["unique_route","branches: [research/f86-fourteen-plateau-repaired-native-20261225]"],
 ["matching_schema","pins.get('schema')!='p196-r64-fourteen-plateau-repaired-native-v1'"],
 ["contents_read","  contents: read"],["actions_read","  actions: read"],
 ["credentials_not_persisted","persist-credentials: false"],
 ["one_attempt","github.run_attempt == 1"],["bounded_job","timeout-minutes: 150"],
 ["sole_target_label",'- name: "Verify only repaired Fourteen: one new module and one complete endpoint"'],
 ["reviewed_workflow_equality","live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"],
 ["aggregate_projection_bound","if total>16*1024*1024:"]
 ];
 for(const [id,needle]of workflowGuards)check("reviewed_workflow_guard:"+id,workflow.includes(needle));
 check("no_workflow_write_permission",!workflow.includes("contents: write")&&!workflow.includes("actions: write")&&!workflow.includes("pull-requests: write"));
 check("mandatory_precheck_before_runtime",workflow.indexOf(" --check")>0&&workflow.indexOf(" --check")<workflow.indexOf("- name: Restore the exact previously exported runtime"));
 const policy=j("OUTPUT_AND_PRESERVATION_POLICY.json"),omitted=rows.filter(r=>r.path.endsWith(".olean"));
 check("only_two_historical_export_omissions",omitted.length===2&&equal(omitted.map(r=>r.path).sort(),policy.omitted_old_bootstrap_objects.map(r=>r.path).sort())&&policy.old_objects_not_reexecuted===true&&policy.old_objects_unchanged_and_retained_in_frozen_git===true);
 for(const r of policy.omitted_old_bootstrap_objects)check("omitted_original_remains_exact_frozen:"+r.path,equal(r,by.get(r.path)));
 check("one_new_object_and_nine_projection_members",policy.allowed_new_objects.length===1&&policy.allowed_new_objects[0].endsWith(target.module.replaceAll(".","/")+".olean")&&Object.keys(policy.projection_targets).length===9&&policy.projection_file_count===9&&policy.per_file_projection_bytes===16777216&&policy.total_projection_bytes===16777216);
 check("sealed_archive_precedes_projection",policy.original_archive_sealed_before_projection===true&&workflow.indexOf("Read-only byte projection")>workflow.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")&&policy.partial_native_failure_never_accepted===true&&policy.original_collection_root_only===true);
 const final=j("FINALIZATION_CONTRACT.json");check("root_only_three_file_finalization",final.current_gate_disabled===true&&equal(final.allowed_finalization_mutations,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json","the exact new active workflow copied from WORKFLOW.yml"])&&final.root_live_claim_and_unused_branch_required===true&&final.source_or_runtime_mutations_forbidden===true&&final.no_accepted_twelve_reexecution===true&&final.original_run_not_retried===true&&equal(final.exact_scope,scope));
 const rb=JSON.parse(sidecar["SOURCE_READBACK.json"]),order=JSON.parse(sidecar["AUTHOR_INPUT_ORDER.json"]);
 check("author_whole_readback_identity",fp(sidecar["SOURCE_READBACK.json"]).bytes===665799&&fp(sidecar["SOURCE_READBACK.json"]).sha256==="5bcf16a5938c15844103e5d17243e27dda454c1170f8117d6701eed630a55aa4"&&fp(sidecar["AUTHOR_INPUT_ORDER.json"]).sha256==="cd22e01130ffbe84827394b8c23b70293eaef07c1395ee13a6779b6c1bc8ef0a"&&order.candidate===cc.sha);
 check("exact12470_author_report_independent_reproduction",authorReceipt.status==="PASS_EXACT_AUTHOR_REPORT_REPRODUCTION"&&authorReceipt.check_count===12470&&equal(authorReceipt.failed,[])&&authorReceipt.whole_report_equal===true&&authorReceipt.whole_text_count===104);
 check("unique_independent_check_ids",new Set(checks.map(r=>r.check)).size===checks.length);
 const failed=checks.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_CONTROL_DATA":"PASS_INDEPENDENT_CONTROL_DATA",candidate:cc.sha,check_count:checks.length,failed,checks,whole_text_bodies:104,actual_current_files:2062,original_baseline_files_preserved:1969,pure_data_only:true,controller_helper_native_model_original_endpoint_ref_actions:0};
}

