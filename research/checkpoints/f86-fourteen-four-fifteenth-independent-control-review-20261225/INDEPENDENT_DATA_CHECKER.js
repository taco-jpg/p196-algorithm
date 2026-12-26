function verifyFifteenth53Independent(input,H) {
  const {files:F,rows,metadata:M}=input, checks=[];
  const ck=(id,ok)=>checks.push({id,pass:!!ok});
  const J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=s=>H.fingerprint(s);
  const pins=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
  const by=Object.fromEntries(rows.map(r=>[r.path,r]));
  const actual=M.actual_tree.tree.filter(r=>r.type==="blob"),at=Object.fromEntries(actual.map(r=>[r.path,r]));
  const scope={accepted_inputs:53,new_modules:1,new_endpoints:1,native_stages:3};
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  const status="PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE";
  const cfg=M.cfg,raw=M.raw_commit;
  ck("immutable_candidate",raw.sha===cfg.candidate&&raw.tree.sha===cfg.tree&&eq(raw.parents.map(x=>x.sha),["b01434baf369952f5e1aadf40772cb328fa299a9"]));
  ck("actual_current_packet",M.actual_tree.sha===cfg.packet_tree&&M.actual_tree.truncated===false&&actual.length===2558&&rows.length===2558);
  ck("unique_exact_paths",Object.keys(by).length===2558&&Object.keys(at).length===2558&&eq(Object.keys(by).sort(),Object.keys(at).sort()));
  for(const r of rows){
    const a=at[r.path];
    ck("actual_git:"+r.path,!!a&&a.type==="blob"&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);
    ck("safe_identity:"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&r.path&&!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.includes("\0")&&!r.path.split("/").includes("..")&&!r.path.includes("TRANSFER_PRIVATE"));
  }
  const built=H.buildGitTree(rows,H);
  ck("complete_tree_reconstruction",built.sha===cfg.packet_tree&&built.blob_count===2558);
  const treeBy=Object.fromEntries(M.actual_tree.tree.filter(x=>x.type==="tree").map(x=>[x.path,x.sha]));
  for(const t of built.trees)ck("current_subtree:"+t.path,t.path===""?t.sha===cfg.packet_tree:treeBy[t.path]===t.sha);
  const simplified=t=>t.tree.map(({path,mode,type,sha,size})=>({path,mode,type,sha,...(size===undefined?{}:{size})}));
  const parts=cfg.root.split("/");
  for(const name of ["candidate_spine","early_spine","baseline_spine","source_spine","admission_spine","history_spine"]){
    const spine=M[name];
    for(let i=0;i<spine.length;i++)ck("raw_tree_hash:"+name+":"+i,H.hashEntries(spine[i].tree,H)===spine[i].sha&&spine[i].truncated===false);
  }
  for(let i=0;i<3;i++)ck("outside_root_unchanged:"+i,eq(simplified(M.candidate_spine[i]).filter(x=>x.path!==parts[i]),simplified(M.early_spine[i]).filter(x=>x.path!==parts[i])));
  ck("current_spine",M.candidate_spine[0].sha===cfg.tree&&M.candidate_spine.at(-1).sha===cfg.packet_tree);
  ck("baseline_authentic_spine",M.baseline_commit.sha==="cfda06fa3779c6067bacbcefa00816abbfbdb824"&&M.baseline_spine[0].sha===M.baseline_commit.tree.sha&&M.baseline_spine.at(-1).sha==="08972354fc6233d505e7478869e0ecee3512d046");
  ck("source_authentic_spine",M.source_commit.sha==="88779732c1e0cfe8334961c7ffa4f8dec2fcc33a"&&M.source_commit.parents[0].sha==="82be700eac045dd95701d657bbb0c2463ad88db1"&&M.source_spine[0].sha===M.source_commit.tree.sha&&M.source_spine.at(-1).sha==="3a914b8486b5d7e6d1436b9b1b2e11ba7762ae46");
  const earlyEntries=Object.fromEntries(M.early_spine.at(-1).tree.map(x=>[x.path,x]));
  const currentEntries=Object.fromEntries(M.candidate_spine.at(-1).tree.map(x=>[x.path,x]));
  for(const [p,e] of Object.entries(earlyEntries))ck("early_entry_unchanged:"+p,eq(e&&{mode:e.mode,type:e.type,sha:e.sha},currentEntries[p]&&{mode:currentEntries[p].mode,type:currentEntries[p].type,sha:currentEntries[p].sha}));
  const baseRows=rows.filter(x=>x.path.startsWith("original51/"));
  const sourceRows=rows.filter(x=>x.path.startsWith("source_current/"));
  const historyRows=rows.filter(x=>x.path.startsWith("history/unfinalized53/"));
  ck("complete_graft_counts",baseRows.length===2392&&sourceRows.length===42&&historyRows.length===61);
  ck("baseline_tree_identity",treeBy.original51==="08972354fc6233d505e7478869e0ecee3512d046");
  ck("source_tree_identity",treeBy.source_current==="3a914b8486b5d7e6d1436b9b1b2e11ba7762ae46");
  ck("historical_tree_identity",treeBy["history/unfinalized53"]==="52dae820fef706264817c68ab35906ee5d2300d3"&&M.history_commit.sha==="875525e9246b7f5320e73c4889fe44f17d973cf0"&&M.history_spine[0].sha===M.history_commit.tree.sha&&M.history_spine.at(-1).tree.some(x=>x.path==="f86-fourteen-four-fifteenth-native-preparation-20261225"&&x.sha===treeBy["history/unfinalized53"]));
  ck("exact_118_additions",2558-(2392+42+6)===118);
  const bodyMap=J("BODY_BINDINGS.json"),mapRows=bodyMap.rows,mapBy=Object.fromEntries(mapRows.map(r=>[r.path,r]));
  ck("self_excluding_body_map",mapRows.length===2555&&Object.keys(mapBy).length===2555&&eq(bodyMap.excluded,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])&&F["BODY_BINDINGS.json"]===F["SOURCE_MANIFEST.json"]);
  ck("exact_pin_set",Object.keys(pins.files).length===2557&&eq(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  for(const [p,sha] of Object.entries(pins.files))ck("pin_sha256:"+p,sha===by[p].sha256);
  ck("map_path_set",eq(Object.keys(mapBy).sort(),rows.filter(r=>!bodyMap.excluded.includes(r.path)).map(r=>r.path).sort()));
  for(const [p,s] of Object.entries(F)){
    const id=fp(s),r=by[p];
    ck("whole_current_body:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===id[k]));
  }
  ck("exact115_recipe",J("AUTHOR_DATA_INPUT_RECIPE.json").paths.length===115&&eq(Object.keys(F),J("AUTHOR_DATA_INPUT_RECIPE.json").paths));
  ck("scope_disabled",pins.enabled===false&&pins.schema==="p196-r64-fourteen-four-fifteenth-native-v1"&&eq(pins.new_scope,scope)&&eq(req.approved_scope,scope));
  ck("limits_unchanged",eq(pins.limits,limits)&&eq(req.limits,limits)&&eq(J("original51/gate_pins.json").limits,limits));
  ck("runtime_unchanged",eq(pins.runtime,J("original51/gate_pins.json").runtime));
  ck("required_current_schema",req.schema===1&&req.required_status===status&&req.current_file_count===2558&&req.pin_count===2557&&req.immutable_approval_count===2556);
  ck("single_review_exclusion",req.immutable_approval_excludes_only==="INDEPENDENT_CONTROL_REVIEW.json"&&req.approved_handoff_file==="ACCEPTED53_HANDOFF.json"&&eq(req.descriptor_exact_keys,["file","sha256"]));
  ck("pending_approval_honest",J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_SOURCE_CONTROL_REVIEW"&&pins.activation_blockers.length===2&&J("READINESS.json").current_independent_control_review===null);
  ck("exact_descriptor",eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]}));
  const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
  ck("actual_f1_issuance",eq(claim,{taskId:"p196-r64-fourteen-four-fifteenth-native-53-1-1",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798323616267,status:"active",resultEventId:null,updatedAt:1798322716267})&&eq(req.current_claim,claim)&&pins.native_task_fence===1);
  ck("fresh_route",pins.proposed_branch==="research/f86-fourteen-four-fifteenth-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-fourteen-four-fifteenth-native-20261225.yml");
  const final=J("FINALIZATION_CONTRACT.json");
  ck("root_live_authority_required",final.root_only_dispatch_and_intake===true&&final.snapshot_is_not_a_live_lease_claim===true&&final.claim_recovery_requires_explicit_current_authority_amendment===true&&eq(final.current_claim_snapshot,claim)&&final.future_preflight_required===true);
  ck("exact_finalization_surface",final.permitted_finalization.length===3&&final.approved_immutable_map_excludes_only==="INDEPENDENT_CONTROL_REVIEW.json"&&eq(final.descriptor_keys,["file","sha256"])&&final.optional_local_project_preflight_executed===false);
  ck("six_code_paths",eq(req.code_files,["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original51/run_gate.py","original51/original50/run_gate.py"]));
  for(const p of req.code_files)ck("executed_code:"+p,fp(F[p]).sha256===req.approved_code_sha256[p]&&req.approved_code_sha256[p]===pins.files[p]);
  const oldpins=J("original51/gate_pins.json"),oldReview=J("original51/INDEPENDENT_CONTROL_REVIEW.json");
  ck("genuine_old_review",oldReview.schema===1&&oldReview.status==="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"&&oldReview.candidate.commit==="f487785ca322247a5619571dd81078dc2d433a60"&&fp(F["original51/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43");
  ck("old_genuine_immutable_map",eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  ck("old_approved_workflow_handoff",oldReview.approved_workflow_sha256===oldpins.files["WORKFLOW.yml"]&&oldReview.approved_input_handoff_sha256===oldpins.files["ACCEPTED51_HANDOFF.json"]);
  ck("old_active_scope_history",oldpins.enabled===true&&oldpins.native_task_fence===3&&eq(oldpins.new_scope,{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9}));
  for(const r of J("BASELINE51_PRESERVATION.json").files){
    const c=by[r.current_path],original=r.original_path;
    ck("baseline2392:"+original,r.current_path==="original51/"+original&&!!c&&["bytes","sha256","git_blob_sha1","mode"].every(k=>c[k]===r[k])&&r.sha256===(original==="gate_pins.json"?fp(F["original51/gate_pins.json"]).sha256:oldpins.files[original]));
  }
  ck("all_baseline_recoverable",J("BASELINE51_PRESERVATION.json").files.length===2392&&Object.keys(oldpins.files).length===2391);
  for(const [p,sha] of Object.entries(oldReview.approved_code_sha256))ck("prior_code_approval:"+p,pins.files["original51/"+p]===sha);
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])ck("unchanged_implementation:"+p,F[p]===F["original51/"+p]);
  const code=F["run_gate.py"],workflow=F["WORKFLOW.yml"];
  for(const [p,dpath,count]of [["run_gate.py","CONTROLLER_DELTA.json",9],["WORKFLOW.yml","WORKFLOW_DELTA.json",8]]){
    const d=J(dpath);let s=F["original51/"+p],back=F[p];
    ck("delta_group_count:"+p,d.groups.length===count);
    for(let i=0;i<d.groups.length;i++){const g=d.groups[i];ck("delta_forward_count:"+p+":"+i,s.split(g.before).length-1===g.occurrences);ck("delta_before:"+p+":"+i,eq(fp(g.before),g.before_identity));ck("delta_after:"+p+":"+i,eq(fp(g.after),g.after_identity));s=s.split(g.before).join(g.after);}
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];ck("delta_inverse_count:"+p+":"+i,back.split(g.after).length-1===g.occurrences);back=back.split(g.after).join(g.before);}
    ck("whole_forward_inverse:"+p,s===F[p]&&back===F["original51/"+p]&&eq(fp(back),d.before)&&eq(fp(s),d.after));
  }
  const cd=J("CONFIG_DELTA.json");let inv={...pins};delete inv.files;
  ck("config_group_count",cd.groups.length===16&&cd.excluded_map_key==="files");
  for(const g of [...cd.groups].reverse()){ck("config_current:"+g.key,Object.hasOwn(inv,g.key)===g.had_after&&(!g.had_after||eq(inv[g.key],g.after)));if(g.had_before)inv[g.key]=g.before;else delete inv[g.key];}
  const oldNoFiles={...oldpins};delete oldNoFiles.files;ck("whole_config_inverse",eq(inv,oldNoFiles));
  const unit=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  ck("unchanged3921_native",unit(code)===unit(F["original51/run_gate.py"])&&fp(unit(code)).bytes===3921&&fp(unit(code)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const nativeTokens=["preexec_fn=limits","proc.wait(timeout=WALL_SECONDS)","os.killpg(proc.pid, signal.SIGKILL)",'row["returncode"] = 124','raise RuntimeError("Actual stage failure: " + label)','"-j1"','"-s65536"','"-DElab.async=false"','"-DwarningAsError=true"','"-DautoImplicit=false"','need(digest(obj) == same_hash','"official_replay"','"imported_audit"'];
  for(const t of nativeTokens)ck("native_semantic:"+t,unit(code).includes(t));
  for(const t of ["os.setsid()","os.sched_setaffinity","resource.RLIMIT_AS","resource.RLIMIT_CPU","resource.RLIMIT_STACK"])ck("resource_helper:"+t,F["runtime_helpers.py"].includes(t));
  for(const t of ['and len(intake["modules"]) == 53','stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444','need(set(snapshot) == set(plan)','"Frozen source/object/link/mode/runtime identity changed"','original_unknown_runtime_fields_preserved=True','original_compiler_binary_sha256=None','original_full_std_inventory=None','len(record["targets"]) == 1 and len(record["stages"]) == 3','record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3'])ck("restoration_receipt:"+t,code.includes(t));

  const manifest=J("accepted_imports.json"),oldManifest=J("original51/accepted_imports.json");
  const components=J("FOURTH_PRUNING_ACCEPTED_COMPONENTS.json"),admission=J("admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json");
  const receipt=J("admitted_fourth_pruning/run.json"),adId=fp(F["admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json"]);
  ck("genuine_admission_origin",M.admission_commit.sha==="f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3"&&M.admission_commit.parents[0].sha==="995217f497f6863b875322cf1db2f0be5c6da6e3"&&M.admission_spine[0].sha===M.admission_commit.tree.sha&&M.admission_spine.at(-1).tree.some(r=>r.path==="ROOT_NATIVE_ACCEPTANCE.json"&&r.sha===adId.git_blob_sha1&&r.size===adId.bytes));
  ck("whole_genuine_admission",adId.bytes===94096&&adId.sha256==="a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8"&&admission.schema===1&&admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION");
  ck("actual_shared_counts_are_three",Number.isInteger(admission.accepted_modules)&&admission.accepted_modules===3&&Number.isInteger(admission.accepted_endpoints)&&admission.accepted_endpoints===3&&admission.accepted_inputs_before===51&&admission.branch_closure_count_after===54&&admission.global_union_count_claimed===false);
  ck("root_admission_source_control",admission.source_control_authorities.genuine_control_review==="c5a1edaa9073f523e9641d1d86bb25c5cff72d50"&&admission.source_control_authorities.control_sha256===fp(F["original51/INDEPENDENT_CONTROL_REVIEW.json"]).sha256&&admission.source_control_authorities.active_source==="cfda06fa3779c6067bacbcefa00816abbfbdb824");
  const orig=admission.original_run,custody=admission.original_selected_custody;
  ck("actual_original_run_identity",orig.head==="cfda06fa3779c6067bacbcefa00816abbfbdb824"&&orig.run===52013113350&&orig.job===160819869876&&orig.attempt===1&&orig.workflow_id===469633120&&orig.status==="success");
  ck("lost_log_and_single_archive_preserved",orig.log_attempts===1&&orig.artifact_attempts===1&&orig.log_outcome==="Transport closed, no complete raw log string; no retry."&&orig.artifact_id===17936834861&&orig.artifact_closed===true);
  ck("selected_original_custody",custody.commit==="995217f497f6863b875322cf1db2f0be5c6da6e3"&&custody.selected_members===22&&custody.full_archive_custody===true&&eq(custody.absent_members,[]));
  ck("all53_first51_exact",manifest.imports.length===53&&eq(manifest.imports.slice(0,51),oldManifest.imports)&&eq(manifest.providers,oldManifest.providers)&&eq(manifest.records,oldManifest.records));
  for(let i=0;i<51;i++)ck("original_provider_record:"+i,eq(manifest.imports[i],oldManifest.imports[i]));
  ck("only_selected_two",components.rows.length===2&&eq(manifest.imports.slice(51),components.rows)&&components.root_acceptance_commit==="f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3"&&eq(components.root_acceptance,admission)&&components.Fifth_dependency===false&&eq(components.selected_modules,admission.targets.slice(0,2).map(t=>t.module)));
  const changed=new Set(["purpose","accepted_roots","imports","authority","fourth_pruning_extension_authority"]);
  ck("no_manifest_authority_weakening",eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.has(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!changed.has(k))))&&eq(manifest.authority,{...oldManifest.authority,historical51_authority_unchanged:true,current_extension:"fourth_pruning_extension_authority"})&&eq(manifest.fourth_pruning_extension_authority,components.authority));
  ck("closed_current_manifest",manifest.enabled===true&&eq(manifest.pending_roots,[])&&eq(manifest.pending_producers,[])&&eq(manifest.context_conflicts,[])&&eq(manifest.accepted_roots,[components.rows[1].module]));
  const getType=(s,endpoint)=>s.split("theorem "+endpoint.split(".").at(-1))[1].split(" := by")[0];
  const getAudit=s=>s.split("\nexample")[1].split(" :=")[0];
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(let i=0;i<2;i++){
    const r=components.rows[i],t=admission.targets[i],p=r.original_acceptance;
    ck("new_admitted_pair:"+i,r.module===t.module&&eq(r.source,t.source)&&eq(r.object,t.object)&&eq(r.imports,t.source_imports)&&t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5&&t.additional_public_premises===0);
    const expected={cohort:"ROOT_THREE_TARGET_ORIGINAL_SELECTED_PAIR",commit:components.root_acceptance_commit,sha256:adId.sha256,receipt:components.receipt_provider,accepted_modules:3,accepted_endpoints:3,selected_target_index:i,source_control_authorities:admission.source_control_authorities,original_run:orig,original_selected_custody:custody,original_target:receipt.targets[i],stages:receipt.stages.slice(i*3,i*3+3),full_public_type:t.complete_source_type,full_audit_type:t.complete_literal_audit_type,public_telescope:t.public_telescope,audit:t.audit,endpoint_axioms:t.endpoint_axioms,trace_sha256:null,canonical_replay_key:null,qualifications:admission.qualifications};
    ck("complete_new_pair_acceptance:"+i,eq(p,expected));
    for(const role of ["source","object","audit"]){const v=t[role];ck("new_saved_provider:"+i+":"+role,v.kind==="repository_file"&&v.repository==="taco-jpg/p196-algorithm"&&v.commit===custody.commit&&v.mode==="100644"&&v.original_zip_mode===33188&&v.original_permission_mode===420&&/^[0-9a-f]{40}$/.test(v.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(v.sha256));}
    const src=F["admitted_fourth_pruning/sources/"+t.label+".lean.txt"],aud=F["admitted_fourth_pruning/audits/"+t.label+".lean.txt"];
    for(const [role,s]of [["source",src],["audit",aud]])ck("whole_original_pair:"+i+":"+role,["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(s)[k]===t[role][k]));
    ck("original_full_type:"+i,getType(src,t.endpoints[0])===t.complete_source_type&&getAudit(aud)===t.complete_literal_audit_type&&t.complete_source_type.startsWith(t.public_telescope)&&t.complete_literal_audit_type.startsWith(t.public_telescope));
    ck("original_pair_imports:"+i,eq(imports(src),r.imports)&&eq(imports(aud),[r.module]));
  }
  ck("exact_shared_receipt",fp(F["admitted_fourth_pruning/run.json"]).sha256===admission.native_receipt.sha256&&receipt.source_commit===orig.head&&receipt.pins_sha256===fp(F["original51/gate_pins.json"]).sha256&&receipt.status==="passed"&&receipt.native_processes_started===9&&receipt.native_launch_attempts===9&&receipt.targets.length===3&&receipt.stages.length===9);
  const allowed=["propext","Classical.choice","Quot.sound"];
  for(let i=0;i<3;i++){
    const a=admission.targets[i],t=receipt.targets[i],name=a.endpoints[0];
    ck("admitted_original_target:"+i,t.module===a.module&&t.status==="passed"&&t.source_sha256===a.source.sha256&&t.audit_sha256===a.audit.sha256&&t.object_sha256===a.object.sha256&&t.trace_sha256===null&&a.trace_sha256===null&&t.canonical_replay_key===null&&a.canonical_replay_key===null&&eq(t.endpoint_axioms,{[name]:allowed})&&eq(a.endpoint_axioms,t.endpoint_axioms));
    ck("actual_axiom_alias_schema:"+i,a.audit_print_names?.[name]===name&&a.endpoints.length===1);
  }
  for(let i=0;i<9;i++){
    const s=receipt.stages[i],t=admission.targets[Math.floor(i/3)],pc=s.postcheck,log=F["admitted_fourth_pruning/logs/"+s.log];
    const expectedObjects=Object.fromEntries(admission.targets.slice(0,Math.floor(i/3)+1).map(t=>[t.module.replaceAll(".","/")+".olean",t.object.sha256]));
    ck("original_exact_stage:"+i,s.module===t.module&&s.stage===["compile","official_replay","imported_audit"][i%3]&&s.returncode===0&&s.status==="passed"&&eq(Object.fromEntries(Object.keys(admission.exact_native_commands[i]).map(k=>[k,s[k]])),admission.exact_native_commands[i]));
    ck("original_log_identity:"+i,typeof log==="string"&&fp(log).sha256===s.log_sha256&&!log.includes("sorryAx")&&(i%3!==1||log===""));
    if(i%3!==1){const hits=[...log.matchAll(/'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/g)];ck("original_exact_axiom_report:"+i,hits.length===1&&hits[0][1]===t.endpoints[0]&&eq((hits[0][2]||"").split(",").map(s=>s.trim()).filter(Boolean),allowed));}
    ck("original_objects_after_stage:"+i,pc.status==="passed"&&pc.accepted_import_count===51&&pc.actual_link_count===51&&eq(pc.new_object_hashes,expectedObjects)&&eq(pc.restored_objects,{status:"passed",count:51})&&eq(pc.failures,[])&&eq(pc.mode_failures,[]));
    ck("original_runtime_after_stage:"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.manifest_sha256===pins.runtime.inventory.sha256&&eq(pc.runtime.missing,[])&&eq(pc.runtime.extra,[])&&eq(pc.runtime.changed,[]));
  }
  ck("unknowns_not_filled",receipt.original_compiler_binary_sha256===null&&receipt.original_full_std_inventory===null&&receipt.original_unknown_runtime_fields_preserved===true&&admission.original_compiler_binary_sha256===null&&admission.original_full_std_inventory===null&&eq(receipt.runtime,pins.runtime)&&eq(admission.runtime,pins.runtime));
  ck("original_accepted51_snapshot",eq(receipt.accepted_import_snapshot,Object.fromEntries(oldManifest.imports.map(r=>[r.module.replaceAll(".","/")+".olean",r.object.sha256])))&&eq(receipt.latest_postcheck,receipt.stages.at(-1).postcheck));

  const target=pins.targets[0],contract=J("CURRENT_ENDPOINT_CONTRACT.json"),sr=J("source_current/INDEPENDENT_SOURCE_REVIEW.json"),authority=pins.source_authorities[target.module],sourceBinding=J("SOURCE_CURRENT_BINDINGS.json");
  ck("one_target",pins.targets.length===1&&target.endpoints.length===1&&eq(J("ENDPOINTS.json").endpoints,[contract])&&target.module===contract.module&&target.endpoints[0]===contract.endpoint);
  ck("source_review_original_schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit==="82be700eac045dd95701d657bbb0c2463ad88db1"&&sr.module===target.module&&sr.endpoint===target.endpoints[0]&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1})&&sr.static_verification.check_count===963&&sr.static_verification.current_whole_files===34&&sr.native_acceptance===null);
  ck("genuine_source_bytes",fp(F[authority.file]).bytes===41548&&fp(F[authority.file]).sha256==="c3db1811edb6b7d753b4e19f2552a0941c2ac5f5b69d95c66b8e1fd2e04b949f"&&fp(F[authority.bindings_file]).sha256===authority.bindings_sha256&&fp(F[authority.bindings_file]).bytes===authority.bindings_bytes);
  for(const r of sourceBinding.files)ck("source42:"+r.path,r.current_path==="source_current/"+r.path&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(F[r.current_path])[k]===r[k]));
  ck("all_source42",sourceBinding.files.length===42&&sourceBinding.complete_candidate_files===34&&sourceBinding.complete_review_additions===8&&sourceBinding.review_commit===authority.review_commit);
  const src=F[target.source_file],aud=F[target.audit_file],st=getType(src,target.endpoints[0]),au=getAudit(aud),tel=contract.public_telescope;
  ck("target_source_pin",fp(src).bytes===16321&&fp(src).sha256==="355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c"&&target.source_sha256===sr.source.sha256);
  ck("target_audit_pin",fp(aud).bytes===8295&&fp(aud).sha256==="fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1"&&target.audit_sha256===sr.audit.sha256);
  ck("complete_source_type",st===sr.complete_source_type&&st===contract.literal_type&&contract.full_declaration==="theorem "+target.endpoints[0].split(".").at(-1)+st&&fp(st).sha256===contract.literal_type_sha256);
  ck("complete_literal_audit_type",au===sr.complete_literal_audit_type&&au===contract.audit_literal_type&&fp(au).sha256===contract.audit_literal_type_sha256);
  ck("public_telescope_exact",tel===sr.public_telescope&&st.startsWith(tel)&&au.startsWith(tel)&&(tel.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(tel.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
  ck("original17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&contract.original_binders===17&&contract.original_premises===14&&contract.conclusion_implications===5&&contract.additional_public_premises===0);
  ck("five_conclusion_antecedents",st.slice(tel.length).trimStart().startsWith("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
  ck("full_previous_conclusion_retained",contract.retained_entire_pruning_conclusion===true&&J("source_current/SOURCE_CONTRACT.json").entire_parent_conclusion_retained===true&&J("source_current/SOURCE_CONTRACT.json").original_support_rows_deleted===0&&eq(contract.literal_support,J("original51/ENDPOINTS.json").endpoints[0].literal_support)&&contract.literal_support.length===12);
  ck("exact_target_imports",eq(imports(src),target.source_imports)&&eq(imports(aud),[target.module])&&eq(target.source_imports,[components.rows[1].module]));
  ck("exact_axiom_prints",eq([...src.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),[target.endpoints[0].split(".").at(-1)])&&eq([...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),target.endpoints));
  const closure=J("EXACT_SOURCE_CLOSURE.json"),frozen=J("source_current/EXACT_SOURCE_CLOSURE.json"),resolution=J("DEPENDENCY_ADMISSION_RESOLUTION.json");
  const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph={[target.module]:target.source_imports},full={...graph,...targetGraph};
  ck("actual_minimal53_graph",eq(closure.accepted_graph,graph)&&eq(closure.target_graph,targetGraph)&&eq(closure.graph,full)&&closure.accepted_inputs===53&&closure.pending_inputs===0&&closure.pending_admission_inputs===0&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3);
  ck("exact54_90_5",Object.keys(full).length===54&&closure.total_nodes===54&&Object.values(full).flat().filter(x=>x.startsWith("P196.")).length===90&&closure.project_edges===90&&Object.values(full).flat().filter(x=>x==="Std").length===5&&closure.standard_edges===5);
  const seen=new Set(),visiting=new Set();let valid=true;
  function visit(n){if(n==="Std")return;if(!Object.hasOwn(full,n)||visiting.has(n)){valid=false;return;}if(seen.has(n))return;visiting.add(n);for(const d of full[n])visit(d);visiting.delete(n);seen.add(n);}
  visit(target.module);ck("all_and_only_reachable",valid&&seen.size===54&&eq([...seen].sort(),Object.keys(full).sort()));
  ck("Fifth_not_dependency",!Object.hasOwn(full,admission.targets[2].module));
  ck("historical_frozen_pending_exact",frozen.accepted_inputs===51&&frozen.pending_inputs===2&&frozen.native_acceptance===null&&frozen.new_object===null&&eq(frozen.graph,full)&&eq({...frozen.accepted_graph,...frozen.pending_graph},graph)&&eq(resolution.historical_fifteenth_source_closure,frozen)&&resolution.historical_source_freeze_labels_unchanged===true);
  ck("separate_native_resolution",resolution.current_native_admission.commit===components.root_acceptance_commit&&eq(resolution.current_accepted_rows,components.rows)&&resolution.native_acceptance_of_new_targets===null&&resolution.Fifth_dependency===false);
  const output=J("OUTPUT_AND_PRESERVATION_POLICY.json");
  ck("original_four_binaries_honest",output.old_objects_omitted_only_from_future_export.length===4&&output.old_packet_files_still_required_at_checkout_and_preflight===2392&&output.old_objects_omitted_only_from_future_export.every(r=>by[r.packet_path]?.sha256===r.sha256&&r.packet_path.startsWith("original51/")));
  ck("no_current_native_admission",contract.native_acceptance===null&&J("READINESS.json").native_acceptance===null&&J("ACCEPTED53_HANDOFF.json").new_consumer_accepted===false);
  for(const token of ["contents: read","actions: read","cancel-in-progress: false","github.run_attempt == 1","timeout-minutes: 150","persist-credentials: false","pins.get('enabled') is not True","--check","if: always()","retention-days: 30"])ck("workflow_guard:"+token,workflow.includes(token));
  ck("exact_active_workflow_byte_guard",workflow.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"));
  ck("one_new_exported_object",output.exact_new_object_paths.length===1&&workflow.includes("allowed_objects={"+JSON.stringify(output.exact_new_object_paths[0])+"}"));
  ck("nine_expected_projection_members",output.post_seal_projection_paths.length===9&&output.post_seal_projection_paths.every(p=>workflow.includes(JSON.stringify(p))));
  ck("sealed_zip_before_projection",workflow.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<workflow.indexOf("# Read-only byte projection")&&workflow.includes("if total>16*1024*1024:")&&workflow.includes("0<=meta['bytes']<=16*1024*1024")&&workflow.includes("Projection failure never changes the sealed artifact or native acceptance"));
  ck("upload_preserves_failed_stage",workflow.includes("actions/upload-artifact@v4")&&workflow.includes("name: f86-fourteen-four-fifteenth-\u0024{{ github.run_id }}-\u0024{{ github.run_attempt }}")&&workflow.includes("if-no-files-found: error"));
  ck("restoration_only_current_inputs",code.includes("return baseline.validate_original_authority(prior,prior_pins,helper,restore)")&&!code.includes("baseline.main(")&&code.includes('new_consumer_accepted')&&code.includes('and ADMITTED_SCOPE_TARGETS[2] not in full_graph'));
  ck("strict_current_review_schema_consumed",code.includes('review.get("status") == "'+status+'"')&&code.includes('review.get("approved_immutable_input_sha256") == immutable')&&code.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}')&&code.includes('claim["fence"] == 1')&&code.includes('pins["native_task_fence"] == 1'));
  const author=eval(F["AUTHOR_DATA_CHECKER.js"]+"\nverifyFifteenth53Gate")(F,{fingerprint:H.fingerprint,canon:H.canon});
  const authorText=JSON.stringify(author,null,2)+"\n",authorId=fp(authorText);
  ck("complete_author5390_reproduction",author.check_count===5390&&author.failed.length===0&&author.status==="PASS_AUTHOR_FIFTEENTH53_DATA_ONLY");
  ck("whole_author_report_exact",["bytes","sha256","git_blob_sha1","mode"].every(k=>authorId[k]===by["AUTHOR_DATA_CHECKS.json"][k]));
  return {schema:1,status:checks.every(c=>c.pass)?"PASS_INDEPENDENT_FIFTEENTH53_DATA_ONLY":"FAIL_INDEPENDENT_FIFTEENTH53_DATA_ONLY",candidate:cfg.candidate,check_count:checks.length,checks,failed:checks.filter(c=>!c.pass),scope,author_reproduction:{check_count:author.check_count,failed:author.failed.length,exact_report_identity:authorId},execution:{Lean:0,controller:0,project_helpers:0,AST:0,model:0,original_log_acquisitions:0,original_artifact_acquisitions:0,refs:0},qualifications:["Current control approval only; no new native acceptance.","All115 recipe text bodies were freshly read locally and authenticated against current immutable Git mode/size/blob identities; old unmaterialized binaries reuse exact original51 Git tree and genuine prior approval.","Current claim is an authenticated issuance snapshot. Root must check current same owner/task/fence before finalization; any recovered fence requires an explicit reviewed amendment.","Historical source-only pending labels, lost original raw-console receipt, original full POSIX modes and separate permission modes, and null runtime/trace/key fields remain unchanged."]};
}
