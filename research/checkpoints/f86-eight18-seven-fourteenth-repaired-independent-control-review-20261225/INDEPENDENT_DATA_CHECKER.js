function verifyRepairedFiveIndependent(files,A,H) {
  const checks=[],check=(name,passed)=>checks.push({name,passed:!!passed});
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const j=p=>JSON.parse(files[p]),fpCache={};
  const fp=p=>fpCache[p]||(fpCache[p]=H.fingerprint(files[p]));
  const rows=t=>t.tree.filter(r=>r.type==="blob").map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha}));
  const current=rows(A.tree),tm=Object.fromEntries(current.map(r=>[r.path,r]));
  const manifest=j("BODY_BINDINGS.json"),pins=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json");
  const mm=Object.fromEntries(manifest.rows.map(r=>[r.path,r]));
  const scope={accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15};
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  check("current_raw_commit",A.raw.sha==="73c0bfead61b02d44c4d7fcf568e43d5405b7e1b");
  check("current_raw_tree",A.raw.tree.sha==="b9275a460fdbf7bbb99584d39f2b128f104262a3");
  check("current_sole_early_parent",eq(A.raw.parents.map(r=>r.sha),["3780ef750db64dcfe64c209ce14876d3384abded"]));
  check("early_sole_genuine_source_review",eq(A.earlyRaw.parents.map(r=>r.sha),["bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b"]));
  check("actual_packet_tree",A.tree.sha==="89ed7cc9b43fbc33cbb59637e487968515a55e40"&&A.tree.truncated===false);
  check("actual_regular_file_count",current.length===2497&&current.every(r=>r.mode==="100644"));
  check("actual_path_uniqueness",new Set(current.map(r=>r.path)).size===current.length);
  check("actual_safe_paths",current.every(r=>!r.path.startsWith("/")&&!r.path.split("/").some(x=>!x||x==="."||x==="..")&&!r.path.includes("\\")));
  check("three_manifest_exclusions",eq(manifest.excluded.slice().sort(),["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"]));
  check("duplicate_manifest_bytes",files["BODY_BINDINGS.json"]===files["SOURCE_MANIFEST.json"]);
  check("full_manifest_size",manifest.rows.length===2494&&Object.keys(mm).length===2494);
  check("full_pin_size",Object.keys(pins.files).length===2496);
  check("full_pin_inventory",eq(Object.keys(pins.files).sort(),current.map(r=>r.path).filter(p=>p!=="gate_pins.json").sort()));
  for(const r of current) {
    const m=mm[r.path]||(files[r.path]!==undefined?{path:r.path,...fp(r.path)}:null);
    check("tree_identity:"+r.path,!!m&&eq(r,{path:m.path,mode:m.mode,bytes:m.bytes,git_blob_sha1:m.git_blob_sha1}));
    check("pin_identity:"+r.path,r.path==="gate_pins.json"||!!m&&pins.files[r.path]===m.sha256);
  }
  const reconstructed=H.buildGitTree(current,H);
  check("independent_packet_tree_hash",reconstructed.sha===A.tree.sha);
  for(const t of reconstructed.trees){if(t.path)check("independent_subtree_hash:"+t.path,A.tree.tree.some(r=>r.path===t.path&&r.type==="tree"&&r.sha===t.sha));}
  const readMap=Object.fromEntries(A.reads.map(r=>[r.path,r]));
  for(const p of Object.keys(files).sort()) {
    const h=fp(p),r=tm[p];
    check("complete_body_git:"+p,!!r&&r.bytes===h.bytes&&r.git_blob_sha1===h.git_blob_sha1&&r.mode===h.mode);
    check("complete_body_read_record:"+p,!!readMap[p]&&eq({bytes:readMap[p].bytes,sha256:readMap[p].sha256,git_blob_sha1:readMap[p].git_blob_sha1},{bytes:h.bytes,sha256:h.sha256,git_blob_sha1:h.git_blob_sha1}));
  }
  const old=j("prior/failed_seven_first/gate_pins.json"),prior=j("prior/failed_seven_first/INDEPENDENT_CONTROL_REVIEW.json"),b=j("AUTHOR_BASELINE_BINDINGS.json");
  const baseline=rows(A.baselineTree),bm=Object.fromEntries(baseline.map(r=>[r.path,r])),pm=Object.fromEntries(j("BASELINE47_PRESERVATION.json").rows.map(r=>[r.path,r]));
  check("actual_baseline_commit",A.baselineRaw.sha==="8e772d9cadf33ced1125d004e9493e6477396a9d"&&eq(A.baselineRaw.parents.map(r=>r.sha),["a5c8fe80c44b6f7298a33e64406c313db5ce790d"]));
  check("actual_prior_review_commit",A.priorReviewRaw.sha==="a5c8fe80c44b6f7298a33e64406c313db5ce790d");
  check("baseline_2288",baseline.length===2288&&A.baselineTree.sha==="0bdec560efc54edf200160e77b903f65175c8043");
  check("prior_genuine_status",prior.schema===1&&prior.status==="PASS_EIGHT18_SEVEN_FOURTEENTH47_SOURCE_CONTROL_REVIEW_INACTIVE");
  check("prior_genuine_body_pin",fp("prior/failed_seven_first/INDEPENDENT_CONTROL_REVIEW.json").sha256==="ea0b11e6fe2608a40673f906563b92f62aac282aeb2664ddf2eff02c6e424398");
  check("prior_whole_immutable_map",eq(prior.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  check("prior_scope_limits",eq(prior.approved_scope,scope)&&eq(prior.approved_limits,limits));
  check("prior_review_descriptor",eq(old.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp("prior/failed_seven_first/INDEPENDENT_CONTROL_REVIEW.json").sha256}));
  check("baseline_current_activation",old.enabled===true&&old.activation_blockers.length===0);
  check("baseline_row_binding_count",b.baseRows.length===baseline.length);
  const baseRows=Object.fromEntries(b.baseRows.map(r=>[r.path,r]));
  let modified=0,unchanged=0;
  for(const r of baseline) {
    const bound=baseRows[r.path],pr=pm[r.path],kept=pr&&tm[pr.preserved_path];
    check("baseline_actual_row:"+r.path,!!bound&&bound.mode===r.mode&&bound.bytes===r.bytes&&bound.git_blob_sha1===r.git_blob_sha1);
    check("baseline_preserved_body:"+r.path,!!kept&&eq(kept,{...r,path:pr.preserved_path})&&bound.sha256===pr.sha256);
    check("baseline_prior_pin:"+r.path,r.path==="gate_pins.json"?fp("prior/failed_seven_first/gate_pins.json").git_blob_sha1===r.git_blob_sha1:old.files[r.path]===bound.sha256);
    if(tm[r.path]&&tm[r.path].git_blob_sha1===r.git_blob_sha1)unchanged++;else modified++;
  }
  check("baseline_delta_41_209_0",modified===41&&unchanged===2247&&current.filter(r=>!bm[r.path]).length===209&&baseline.every(r=>tm[r.path]));
  for(const [bindingFile,rawTree,expectedCount] of [["CURRENT_REPAIR_BINDING.json",A.repairTree,135],["ORIGINAL_FAILURE_BINDING.json",A.failureTree,25]]) {
    const bind=j(bindingFile),br=Object.fromEntries(bind.rows.map(r=>[r.path,r])),actual=rows(rawTree);
    check("graft_count:"+bindingFile,actual.length===expectedCount&&bind.rows.length===expectedCount&&bind.packet_tree===rawTree.sha);
    for(const r of actual){const q=br[r.path],cur=tm[bind.prefix+r.path];check("graft_actual_identity:"+bindingFile+":"+r.path,!!q&&q.mode===r.mode&&q.bytes===r.bytes&&q.git_blob_sha1===r.git_blob_sha1&&!!cur&&eq(cur,{...r,path:bind.prefix+r.path})&&mm[cur.path].sha256===q.sha256);}
  }
  for(const [p,n] of [["CONTROLLER_DELTA.json",8],["WORKFLOW_DELTA.json",6]]) {
    const d=j(p),path=p.startsWith("CONTROLLER")?"run_gate.py":"WORKFLOW.yml",before=files["prior/failed_seven_first/"+path],after=files[path];
    check("inverse_group_count:"+path,d.groups.length===n);
    let x=before;
    for(const [i,g]of d.groups.entries()){const count=x.split(g.old).length-1;check("forward_occurrences:"+path+":"+i,count===g.occurrences);x=x.split(g.old).join(g.new);}
    check("whole_forward:"+path,x===after);
    for(const [i,g]of d.groups.slice().reverse().entries()){const count=x.split(g.new).length-1;check("inverse_occurrences:"+path+":"+i,count===g.occurrences);x=x.split(g.new).join(g.old);}
    check("whole_inverse:"+path,x===before);
    check("delta_pins:"+path,eq(d.before,((h)=>({bytes:h.bytes,sha256:h.sha256,git_blob_sha1:h.git_blob_sha1}))(H.fingerprint(before)))&&eq(d.after,((h)=>({bytes:h.bytes,sha256:h.sha256,git_blob_sha1:h.git_blob_sha1}))(H.fingerprint(after))));
  }
  const cd=j("CONFIG_DELTA.json"),strip=v=>Object.fromEntries(Object.entries(v).filter(([k])=>k!=="files"));let config=strip(old);
  check("config_groups11",cd.groups.length===11);
  for(const [i,g]of cd.groups.entries()){check("config_before:"+i,eq(config[g.key],g.old));config[g.key]=g.new;}
  check("whole_config_forward",eq(config,strip(pins)));
  for(const [i,g]of cd.groups.slice().reverse().entries()){check("config_inverse_before:"+i,eq(config[g.key],g.new));config[g.key]=g.old;}
  check("whole_config_inverse",eq(config,strip(old)));
  const scopeCheck=eq(pins.new_scope,scope)&&eq(req.scope,scope)&&eq(pins.limits,limits)&&eq(req.limits,limits);
  check("scope_and_limits_exact",scopeCheck);
  check("disabled_pending_independent_review",pins.enabled===false&&pins.activation_blockers.length>0&&j("INDEPENDENT_CONTROL_REVIEW.json").status!==req.required_approval_status);
  check("descriptor_two_keys",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===fp(pins.control_review.file).sha256);
  check("required_current_status",req.required_approval_status==="PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE");
  check("complete_immutable_map_2495",Object.keys(pins.files).filter(x=>x!=="INDEPENDENT_CONTROL_REVIEW.json").length===2495);
  check("code_map17",Object.keys(req.approved_code_sha256).length===17&&eq(Object.keys(req.approved_code_sha256).sort(),req.approved_code_files.slice().sort()));
  for(const [p,h]of Object.entries(req.approved_code_sha256)){check("code_pin:"+p,pins.files[p]===h&&!!mm[p]&&mm[p].sha256===h);}
  const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
  check("dedicated_actual_claim",eq(claim,b.claim.task)&&claim.taskId==="p196-r64-eight18-seven-fourteenth-repaired-native-47-5-5"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&pins.native_task_fence===1&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000);
  check("fresh_distinct_route",pins.proposed_branch==="research/f86-eight18-seven-fourteenth-repaired-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight18-seven-fourteenth-repaired-native-20261225.yml"&&pins.proposed_branch!==old.proposed_branch);
  const native=j("NATIVE_BODY_BINDING.json"),src=files["run_gate.py"],oldsrc=files["prior/failed_seven_first/run_gate.py"];
  const span=(s,a,z)=>s.slice(s.indexOf(a),s.indexOf(z,s.indexOf(a)));
  const nativeText=span(src,native.begin_marker,native.end_marker);
  check("whole_native_unit_identical",nativeText===span(oldsrc,native.begin_marker,native.end_marker));
  check("native_unit_3921",H.fingerprint(nativeText).bytes===3921&&H.fingerprint(nativeText).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  check("whole_main_identical",src.slice(src.indexOf("def main():"))===oldsrc.slice(oldsrc.indexOf("def main():")));
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","EXACT_SOURCE_CLOSURE.json"])check("unchanged_runtime_intake:"+p,fp(p).git_blob_sha1===bm[p].git_blob_sha1);
  const manifest47=j("accepted_imports.json"),manifest46=j("original46/accepted_imports.json"),handoff=j("ACCEPTED47_HANDOFF.json");
  check("accepted47_exact_old46_plus_one",manifest47.imports.length===47&&manifest46.imports.length===46&&eq(manifest47.imports.slice(0,46),manifest46.imports));
  check("same_original_provider_map",eq(manifest47.providers,manifest46.providers));
  check("accepted47_manifest_descriptor",pins.closure.file==="accepted_imports.json"&&pins.closure.sha256===fp("accepted_imports.json").sha256&&pins.closure.expected_import_count===47);
  check("accepted47_zero_old_proofs",manifest47.old_source_compilations===0&&manifest47.old_replays===0&&manifest47.pending_roots.length===0);
  for(const [i,r]of manifest47.imports.entries()){check("accepted_row_sources_objects:"+i,!!r.source&&!!r.object&&r.source.bytes>0&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.source.sha256)&&/^[0-9a-f]{64}$/.test(r.object.sha256));check("accepted_row_imports_unique:"+i,new Set(r.imports).size===r.imports.length);}
  const last=manifest47.imports[46],admission=j("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json"),run=j("accepted_zero_tail/run.json");
  check("genuine_zero_tail_admission",last.original_acceptance.commit==="737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d"&&fp("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json").sha256===last.original_acceptance.sha256&&admission.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&admission.P196==="UNDECIDED");
  check("admitted_zero_tail_object",last.object.bytes===1635744&&last.object.sha256==="29125a8eacf44f3e8efb471d0bca297843612ab4e88692421fbcaeae3d28ae6d"&&last.object.git_blob==="e912b5fe28d36b494ea01c3f8466c14f33a5c617"&&tm["accepted_zero_tail/OuterElevenTenEightEighteenQFiveNineZeroTail.olean"].git_blob_sha1===last.object.git_blob);
  check("source_original_custody",last.source.commit==="31ca7aa4a07e5df06f3e674306e46502982086a2"&&last.object.commit===last.source.commit&&fp("accepted_zero_tail/Source.lean.txt").sha256===last.source.sha256);
  check("historical_modes_nulls",last.source.original_mode===420&&last.object.original_mode===420&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null);
  check("genuine_original_stage_order",run.status==="passed"&&eq(run.stages.map(s=>s.stage),["compile","official_replay","imported_audit"])&&run.native_processes_started===3&&run.old_source_compilations===0&&run.old_replays===0&&eq(run.stages,last.original_acceptance.stages));
  for(const s of run.stages){const p="accepted_zero_tail/"+s.stage+".log";check("original_stage_log:"+s.stage,s.returncode===0&&s.status==="passed"&&fp(p).sha256===s.log_sha256);check("original_stage_guards:"+s.stage,s.postcheck.status==="passed"&&s.postcheck.restored_objects.count===46&&s.postcheck.restored_objects.status==="passed"&&s.postcheck.mode_failures.length===0&&s.postcheck.failures.length===0&&s.postcheck.runtime.status==="passed"&&s.postcheck.runtime.actual_entries===5151&&Object.values(s.postcheck.new_object_hashes).length===1&&Object.values(s.postcheck.new_object_hashes)[0]===last.object.sha256);}
  check("full_original_allowed_axioms",Object.values(run.targets[0].endpoint_axioms).every(x=>eq(x.slice().sort(),["Classical.choice","Quot.sound","propext"])));
  const closure=j("EXACT_SOURCE_CLOSURE.json"),targets=pins.targets,seen=new Set(manifest47.imports.map(r=>r.module));
  check("graph_counts",closure.total_nodes===52&&closure.project_edges===88&&closure.standard_edges===5&&closure.accepted_inputs===47&&closure.pending_inputs===0&&closure.new_modules===5&&closure.native_stages===15);
  check("graph_actual_counts",Object.keys(closure.graph).length===52&&Object.values(closure.graph).flat().filter(x=>x.startsWith("P196.")).length===88&&Object.values(closure.graph).flat().filter(x=>!x.startsWith("P196.")).length===5);
  check("ordered_targets",eq(closure.ordered_targets,targets.map(t=>t.module))&&targets.length===5);
  for(const r of manifest47.imports)check("accepted_graph:"+r.module,eq(closure.graph[r.module],r.imports));
  for(const [i,t]of targets.entries()){
    check("target_topological_order:"+i,t.source_imports.every(x=>x==="Std"||seen.has(x))&&!seen.has(t.module));seen.add(t.module);
    check("target_graph:"+i,eq(closure.graph[t.module],t.source_imports));
    const a=pins.source_authorities[t.module],v=j(a.public_file),r=j(a.file),s=files[t.source_file],au=files[t.audit_file],ep=t.endpoints[0],name=ep.split(".").at(-1),marker="theorem "+name,start=s.indexOf(marker)+marker.length,end=s.indexOf(":= by",start);
    check("target_source_pin:"+i,fp(t.source_file).sha256===t.source_sha256&&fp(t.source_file).bytes===t.source_bytes&&r.source.sha256===t.source_sha256);
    check("target_audit_pin:"+i,fp(t.audit_file).sha256===t.audit_sha256&&fp(t.audit_file).bytes===t.audit_bytes&&r.audit.sha256===t.audit_sha256&&t.audit_sha256===old.targets[i].audit_sha256);
    check("genuine_current_source_receipt:"+i,a.review_commit==="bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b"&&r.candidate.commit==="d9e136349acd69b5fe62822f8d880e8873009590"&&r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.static_verification.check_count===2141&&fp(a.file).sha256===a.sha256);
    check("per_target_scope:"+i,eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.module===t.module&&r.endpoint===ep&&t.endpoints.length===1);
    check("original_contract:"+i,v.original_binders===17&&v.original_premises===14&&v.conclusion_implications===5&&v.new_premises===0&&r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5);
    check("complete_type_exact_with_declared_separator:"+i,start>marker.length&&s.slice(start,end)===v.complete_source_type+" "&&r.complete_source_type===v.complete_source_type&&r.public_telescope===v.public_telescope&&v.complete_source_type.startsWith(v.public_telescope));
    check("complete_literal_audit_exact:"+i,r.complete_literal_audit_type===v.complete_literal_audit_type&&au.includes("example"+v.complete_literal_audit_type+" := by")&&au.includes("exact "+ep+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&au.split("#print axioms").length===2&&au.includes("#print axioms "+ep));
    check("seventeen_binders_count:"+i,(v.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]*\s*:/g)||[]).length===17);
    check("leading_newline_preserved:"+i,v.complete_source_type.startsWith("\n")&&v.complete_literal_audit_type.startsWith("\n"));
    check("source_imports_exact:"+i,eq((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),t.source_imports));
    check("audit_imports_exact:"+i,eq((au.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[t.module]));
    check("no_proof_bypass:"+i,!/\b(sorry|admit|native_decide|axiom)\b/.test(s)&&!/\b(sorry|admit|native_decide)\b/.test(au));
  }
  check("all52_nodes_reachable_in_order",seen.size===52);
  const runtime=j("runtime_manifest.json"),rr=runtime.files;
  check("runtime5145",rr.length===5145&&new Set(rr.map(r=>r.path)).size===5145);
  check("runtime_types_counts",rr.filter(r=>r.type==="file").length===4672&&rr.filter(r=>r.type==="directory").length===461&&rr.filter(r=>r.type==="symlink").length===12);
  for(const r of rr)check("runtime_record:"+r.path,r.type==="symlink"?!Object.prototype.hasOwnProperty.call(r,"mode")&&typeof r.target==="string":r.type==="file"?r.mode===420||r.mode===493:r.mode===493);
  check("six_runtime_parent_dirs",Object.keys(run.stages[0].postcheck.runtime.hydrator_parent_directories).length===6);
  check("preserved_expected_runtime_digest",run.stages.every(s=>s.postcheck.runtime.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&s.postcheck.runtime.actual_records_sha256===s.postcheck.runtime.expected_records_sha256));
  const codeAssertions=[
    ["restore_failure_propagates",'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'],
    ["mode_failure_propagates",'if result["mode_failures"]:\n            result["status"] = "failed"'],
    ["runtime_failure_propagates",'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'],
    ["whole_root_guard",'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")'],
    ["first_attempt_guard",'GITHUB_RUN_ATTEMPT'],
    ["fixed_stack_compiler_flag",'"-s65536"'],
    ["warning_error_flag",'"-DwarningAsError=true"'],
    ["whole_main_no_old_stage_replay",'old_source_compilations'],
    ["cumulative_new_object_check",'helper.check_state(object_root, plan, objects, frozen, partial)'],
    ["process_group_timeout",'os.killpg(proc.pid, signal.SIGKILL)']
  ];
  for(const [n,s]of codeAssertions)check("reviewed_execution_text:"+n,src.includes(s));
  const w=files["WORKFLOW.yml"],policy=j("OUTPUT_AND_PRESERVATION_POLICY.json"),proj=w.slice(w.indexOf("text_targets={"),w.indexOf("          try:",w.indexOf("text_targets={")));
  check("projection33_unique_members",(proj.match(/^ {14}"/gm)||[]).length===33);
  check("sealed_archive_before_projection",w.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<w.indexOf("text_targets={"));
  check("unchanged16MiB_caps",w.includes("0<=meta['bytes']<=16*1024*1024")&&w.includes("if total>16*1024*1024:")&&policy.per_file_projection_limit===16777216&&policy.aggregate_projection_limit===16777216);
  check("validate_all_members_before_frames",w.indexOf("for name,expected in sorted(text_targets.items())")<w.indexOf("for name,raw in sorted(texts.items())"));
  check("projection_error_not_acceptance",w.includes("'kind':'projection_error'")&&w.includes("'transport_complete':False")&&w.includes("'original_inner_archive':{'bytes':out.stat().st_size,'sha256':digest}")&&w.includes("'native_acceptance_claimed':False"));
  check("archive_always_upload",w.includes("- uses: actions/upload-artifact@v4\n        if: always()")&&w.includes("name: f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}")&&w.includes("if-no-files-found: error"));
  check("new5objects_only",policy.allowed_new_objects.length===5&&policy.allowed_new_objects.every(p=>w.includes('"'+p+'"')));
  check("four_historical_objects_not_exported",policy.old_objects_omitted_only_from_future_export.length===4&&policy.old_objects_omitted_only_from_future_export.every(r=>tm[r.packet_path]?.git_blob_sha1===r.git_blob_sha1));
  check("native_limits_unchanged_outer360",w.includes("timeout-minutes: 360")&&native.outer_minutes===360);
  const fail=j("ORIGINAL_FAILURE_BINDING.json");
  check("failed_original_history",fail.original_run===51985392957&&fail.original_job===160731166023&&fail.original_log_requests===1&&fail.original_artifact_requests===0&&fail.new_objects===0&&fail.replays===0&&fail.audits===0&&fail.selected_custody_only===true);
  const outside=A.outside,rootName="f86-eight18-seven-fourteenth-repaired-native-20261225";
  for(const level of ["global","research","checkpoints"]){const a=outside["current_"+level].tree,b=outside["early_"+level].tree,exception=level==="global"?"research":level==="research"?"checkpoints":rootName;check("only_current_packet_added_vs_actual_parent:"+level,eq(a.filter(r=>r.path!==exception),b.filter(r=>r.path!==exception)));}
  check("no_prior_candidate_packet",!outside.early_checkpoints.tree.some(r=>r.path===rootName));
  check("retained_preparation_checkpoint",outside.current_checkpoints.tree.some(r=>r.path==="f86-eight18-seven-fourteenth-repaired-native-preparation-20261225"&&r.sha==="24163d4d50448edbf241b63ee1e52a596a4e5cad")&&outside.preparation.tree.length===5);
  check("author_exact9961_reproduced",A.authorReproduction.whole_report_exact===true&&A.authorReproduction.check_count===9961&&A.authorReproduction.failed.length===0);
  return {schema:1,status:checks.every(x=>x.passed)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,coverage:{complete_current_text_paths:Object.keys(files).length,actual_current_files:current.length,actual_baseline_files:baseline.length,repair_graft_files:135,failed_original_graft_files:25,independent_tree_hash:reconstructed.sha},execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0}};
}
