/* DATA-only author verification. This file reads supplied strings and records.
 * It does not invoke a controller/helper, parse Python AST, run Lean, evaluate a
 * finite mathematical model, acquire an original endpoint, or modify a ref. */
function verifyEight84Eight83Retry1(input, hash) {
  const files=input.files, records=input.records, fingerprint=hash.fingerprint;
  const checks=[], bad=[];
  const check=(id,ok,detail)=>{const r={check:id,passed:!!ok};if(!ok){r.detail=detail===undefined?null:detail;bad.push(r);}checks.push(r);};
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const text=n=>{if(typeof files[n]!=="string")throw Error("Missing complete DATA body: "+n);return files[n];};
  const json=n=>JSON.parse(text(n));
  const ordered=x=>JSON.stringify(x,null,2)+"\n";
  const id=r=>({bytes:r.size,sha256:r.sha256,git_blob_sha1:r.sha,mode:r.mode});
  const match=(r,e)=>!!r&&r.size===e.bytes&&r.sha256===e.sha256&&r.sha===e.git_blob_sha1&&r.mode===e.mode;
  const recordList=Object.values(records).sort((a,b)=>a.path.localeCompare(b.path));
  const ar="prior/full_gate_before_retry1/";
  const pins=json("gate_pins.json"),oldpins=json(ar+"gate_pins.json");
  const req=json("CONTROL_REVIEW_REQUIREMENTS.json"),base=json("ACTUAL_BASELINE_BINDINGS.json");
  const preservation=json("BASELINE_PRESERVATION.json"),reuse=json("BODY_REUSE_PROVENANCE.json");
  const sourceAuthorities=json("SOURCE_AUTHORITIES.json").targets;
  const pending=json("INDEPENDENT_CONTROL_REVIEW.json");
  const oldreview=json(ar+"INDEPENDENT_CONTROL_REVIEW.json");
  const code=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","preseed_chain.py"];
  check("inactive exact scope",pins.enabled===false&&eq(pins.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
  check("honest pending approval",pending.status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&pending.source_review_is_not_current_controls_approval===true&&pending.root_only_finalization===true);
  check("two-field operative descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===fingerprint(text("INDEPENDENT_CONTROL_REVIEW.json")).sha256);
  check("genuine recovered native fence",oldpins.native_task_fence===1&&pins.native_task_fence===2);
  check("same limits runtime accepted closure",eq(pins.limits,oldpins.limits)&&eq(pins.runtime,oldpins.runtime)&&eq(pins.closure,oldpins.closure));
  check("known exact per-process limits",eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  check("genuine baseline current approval",oldreview.schema===1&&oldreview.status==="PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(oldreview.approved_scope,oldpins.new_scope)&&eq(oldreview.approved_limits,oldpins.limits));
  const oldImmutable=Object.fromEntries(Object.entries(oldpins.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"));
  check("complete1833 original immutable approval",Object.keys(oldImmutable).length===1833&&eq(oldreview.approved_immutable_input_sha256,oldImmutable));
  check("original five-code review",eq(oldreview.approved_code_sha256,Object.fromEntries(code.map(n=>[n,oldpins.files[n]]))));
  check("original workflow and handoff review",oldreview.approved_workflow_sha256===oldpins.files["WORKFLOW.yml"]&&oldreview.approved_input_handoff_sha256===oldpins.files["ACCEPTED46_HANDOFF.json"]);
  check("baseline actual authenticated map",base.rows.length===1835&&base.actual_tree_entry_count===2200&&base.actual_tree_truncated===false&&base.baseline.commit==="5519a10b27cb6bb6cbcd1d6722d4017c54c6b996"&&base.baseline.packet_tree==="cbe4e37a324a907012204c46bf8b0b7d681a6efe");
  const preserved=new Map(preservation.rows.map(r=>[r.original_path,r]));
  for(const r of base.rows){
    const p=preserved.get(r.path),s=p&&records[p.current_path];
    check("baseline exact retained "+r.path,!!p&&eq({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:p.mode},{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode})&&match(s,r));
    if(r.path!=="gate_pins.json")check("baseline actual pin "+r.path,oldpins.files[r.path]===r.sha256);
  }
  check("preservation complete unique1835",preservation.rows.length===1835&&preserved.size===1835&&preservation.all_original_bodies_retained===true);
  check("reuse qualification",reuse.rows.length===1835&&reuse.genuine_baseline_review==="da370dda9037436967649069e7b7a503c49774d4"&&reuse.original_failure_qualification.includes("ZIP has not been acquired"));
  check("current exact pin domain",eq(Object.keys(pins.files).sort(),recordList.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
  for(const r of recordList){
    check("current mode/type/pin "+r.path,r.mode==="100644"&&r.type==="blob"&&Number.isInteger(r.size)&&r.size>=0&&/^[0-9a-f]{40}$/.test(r.sha)&&/^[0-9a-f]{64}$/.test(r.sha256)&&(r.path==="gate_pins.json"||pins.files[r.path]===r.sha256));
  }
  for(const name of Object.keys(files).sort()){
    const f=fingerprint(text(name));
    check("complete held body "+name,match(records[name],f));
  }
  check("required exact counts",eq(req.current_file_counts,{all_files:recordList.length,gate_pins_files:recordList.length-1,independent_immutable_approval_rows:recordList.length-2,source_manifest_rows:recordList.length-4,body_bindings_rows:recordList.length-3}));
  check("required reviewer schema",req.required_status==="PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.required_fields.approved_scope,pins.new_scope)&&eq(req.required_fields.approved_limits,pins.limits)&&eq(req.required_fields.approved_code_sha256,code)&&req.required_fields.approved_immutable_input_sha256.rows===recordList.length-2&&eq(req.descriptor_exact_fields,["file","sha256"]));
  const invertLiteral=(file,deltaFile,expectedGroups)=>{
    const d=json(deltaFile);let forward=text(ar+file),reverse=text(file);
    check(deltaFile+" declared groups",d.exact_groups===expectedGroups&&d.groups.length===expectedGroups);
    for(const [i,g] of d.groups.entries()){
      const n=forward.split(g.before).length-1;
      check(deltaFile+" forward occurrence "+i,n===g.occurrences&&g.before!==g.after);
      forward=forward.split(g.before).join(g.after);
    }
    for(const [i,g] of [...d.groups].reverse().entries()){
      const n=reverse.split(g.after).length-1;
      check(deltaFile+" inverse occurrence "+i,n===g.occurrences);
      reverse=reverse.split(g.after).join(g.before);
    }
    check(deltaFile+" complete forward",forward===text(file));
    check(deltaFile+" complete inverse",reverse===text(ar+file));
    check(deltaFile+" original pin",d.baseline.sha256===fingerprint(text(ar+file)).sha256);
    check(deltaFile+" current pin",d.current.sha256===fingerprint(text(file)).sha256);
  };
  invertLiteral("run_gate.py","CONTROLLER_DELTA.json",7);
  invertLiteral("WORKFLOW.yml","WORKFLOW_DELTA.json",7);
  const cfg=json("CONFIG_DELTA.json"),p={...oldpins};
  for(const [i,g] of cfg.groups.entries()){
    check("config original group "+i,Object.hasOwn(p,g.key)===g.before_present&&(!g.before_present||eq(p[g.key],g.before)));
    if(g.after_present)p[g.key]=g.after;else delete p[g.key];
  }
  check("configuration current nonfiles",eq(Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files")),Object.fromEntries(Object.entries(pins).filter(([k])=>k!=="files"))));
  const q={...pins};for(const g of [...cfg.groups].reverse()){if(g.before_present)q[g.key]=g.before;else delete q[g.key];}q.files=oldpins.files;
  check("configuration whole inverse",ordered(Object.fromEntries(cfg.original_key_order.map(k=>[k,q[k]])))===text(ar+"gate_pins.json"));
  check("configuration groups count",cfg.groups.length===12&&cfg.exact_groups===12);
  const controller=text("run_gate.py"),oldController=text(ar+"run_gate.py"),workflow=text("WORKFLOW.yml"),oldWorkflow=text(ar+"WORKFLOW.yml");
  const stage=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  const suffix=s=>s.slice(s.indexOf("def bind_restored("));
  const main=s=>s.slice(s.indexOf("def main("));
  const native=json("NATIVE_BODY_DELTA.json");
  check("native3921 exact",stage(controller)===stage(oldController)&&eq(fingerprint(stage(controller)),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,native.native_stage_body[k]])))&&fingerprint(stage(controller)).bytes===3921);
  check("restoration17935 exact",suffix(controller)===suffix(oldController)&&fingerprint(suffix(controller)).bytes===17935&&fingerprint(suffix(controller)).sha256==="59847b0cca6022f85d21a42334fd5249856554bdc82fb1fc3ecba68332a80bdb");
  check("main12322 exact",main(controller)===main(oldController)&&fingerprint(main(controller)).bytes===12322&&fingerprint(main(controller)).sha256==="01a485199e21d28e36932f465d7beed75634758cbfbfb963c024005763ba3e22");
  for(const n of code.slice(1))check("unchanged exact helper "+n,pins.files[n]===oldpins.files[n]);
  for(const n of ["accepted_imports.json","runtime_manifest.json","EXACT_SOURCE_CLOSURE.json","ACCEPTED46_HANDOFF.json","CHAIN3_INPUT_RECORDS.json","SOURCE_ADMISSION_RESOLUTION.json"])check("unchanged exact authority "+n,pins.files[n]===oldpins.files[n]);
  const old43=Object.keys(pins.files).filter(n=>n.startsWith("original43/"));
  check("whole1572 original43 preserved",old43.length===1572&&old43.every(n=>pins.files[n]===oldpins.files[n]));
  const imports=json("accepted_imports.json"),closure=json("EXACT_SOURCE_CLOSURE.json"),handoff=json("ACCEPTED46_HANDOFF.json");
  check("accepted46 original custody",imports.imports.length===46&&imports.old_source_compilations===0&&imports.old_replays===0&&imports.canonical_key_updates===0&&handoff.root_native_admission.commit==="1ac2858c27029f8b59831ef59f09e1a9655972d9");
  check("source authority equality",eq(sourceAuthorities,pins.source_authorities)&&eq(req.genuine_source_reviews,sourceAuthorities));
  const endpoints=json("ENDPOINTS.json").endpoints,oldEndpoints=json(ar+"ENDPOINTS.json").endpoints;
  const graph=Object.fromEntries(imports.imports.map(r=>[r.module,r.imports]));
  const available=new Set([...Object.keys(graph),"Std","Init"]);
  for(const [i,t] of pins.targets.entries()){
    const spec=sourceAuthorities[t.module],review=json(spec.file),src=text(spec.source_file),aud=text(spec.audit_file);
    check("source receipt schema "+i,review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="6569f3cc1f37889a68fcc884a134a2e2a51cc89b"&&review.module===t.module&&review.endpoint===t.endpoints[0]&&eq(review.exact_source_scope,{new_modules:1,endpoints:1}));
    check("source receipt body "+i,match(records[spec.file],spec)&&spec.review_commit==="24f60ca9eb3affa3b7cfe92ccdcb2be0d594eb58");
    check("source repair classification "+i,review.classification===(i===0?"OBSERVED_ERROR_REPAIR":"STATIC_ONLY_PREVENTIVE_REPAIR")&&review.original_native_attempts===(i===0?1:0)&&review.current_native_attempts===0);
    check("complete versus historical header counts "+i,review.complete_theorem_header_count===(i===0?23:42)&&review.historical_author_by_pattern_count===(i===0?22:41));
    check("actual complete source scope "+i,eq(review.scope,{accepted_inputs:46,selected_in_current_source_packet:2,full_endpoints_in_packet:2,current_graph_nodes:48,project_edges:84,standard_edges:5,current_native_acceptance:false})&&review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5);
    check("source independent review qualifications "+i,review.source_delta.exact_groups===2&&review.source_delta.only_inserted_change_commands===true&&review.source_delta.full_inverse_passed===true&&review.static_verification.check_count===899&&eq(review.static_verification.failed,[])&&Object.values(review.execution).every(x=>x===0));
    for(const role of ["source","audit"]){
      const body=role==="source"?src:aud,f=fingerprint(body),name=t[role+"_file"];
      check("exact selected "+role+" "+i,match(records[name],f)&&match(records[spec[role+"_file"]],f)&&f.sha256===t[role+"_sha256"]&&f.bytes===t[role+"_bytes"]&&f.sha256===review[role].sha256&&f.bytes===review[role].bytes);
      check("exact "+role+" imports "+i,eq([...body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t[role+"_imports"]));
    }
    const marker="theorem "+t.endpoints[0].split(".").at(-1);
    const sourceType=src.split(marker)[1]?.split(" := by")[0],auditType=aud.split("\nexample")[1]?.split(" :=")[0];
    check("unique public endpoint "+i,src.split(marker).length===2&&aud.split("\nexample").length===2&&eq([...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints));
    check("full exact source type initialLF "+i,sourceType===review.complete_source_type&&sourceType===endpoints[i].literal_type&&sourceType===oldEndpoints[i].literal_type&&sourceType.startsWith("\n"));
    check("full literal audit initialLF "+i,auditType===review.complete_literal_audit_type&&auditType===endpoints[i].audit_literal_type&&auditType===oldEndpoints[i].audit_literal_type&&auditType.startsWith("\n"));
    check("exact target dependency order "+i,!available.has(t.module)&&t.source_imports.every(n=>available.has(n))&&eq(t.audit_imports,[t.module])&&eq(t.audit_print_names,{[t.endpoints[0]]:t.endpoints[0]}));
    graph[t.module]=t.source_imports;available.add(t.module);
  }
  check("48-node84-project5Std closure",eq(closure.graph,graph)&&Object.keys(graph).length===48&&closure.project_edges.length===84&&closure.standard_edges.length===5&&closure.accepted_inputs===46&&closure.pending_inputs===0);
  check("actual source constants copied",controller.includes('review["complete_theorem_header_count"] == (23 if index == 0 else 42)')&&controller.includes('review["historical_author_by_pattern_count"] == (22 if index == 0 else 41)')&&controller.includes('review["static_verification"]["check_count"] == 899'));
  const constant=name=>{const line=controller.split("\n").find(l=>l.startsWith(name+" = json.loads("));if(!line)throw Error("Missing "+name);return JSON.parse(JSON.parse(line.slice((name+" = json.loads(").length,-1)));};
  check("literal source authorities constant",eq(constant("EXACT_SOURCE_AUTHORITIES"),pins.source_authorities));
  check("literal target hashes constant",eq(constant("EXACT_TARGETS"),pins.targets.map(t=>[t.module,t.source_sha256,t.audit_sha256])));
  check("route controller exact",controller.includes('BRANCH = "'+pins.proposed_branch+'"\n')&&pins.proposed_branch==="research/f86-eight16-eightyfour-eightythree-retry1-native-20261225");
  check("route workflow exact",workflow.includes(pins.proposed_branch)&&workflow.includes(pins.proposed_workflow)&&workflow.includes("research/checkpoints/f86-eight16-eightyfour-eightythree-retry1-native-20261225"));
  check("workflow schema exact",workflow.includes(pins.schema)&&!workflow.includes("retry1-native-v1")&&workflow.includes("timeout-minutes: 240"));
  const claim=json("ACTUAL_NATIVE_CLAIM.json").task,lease=json("CURRENT_LEASE_SNAPSHOT.json");
  check("exact genuine native snapshot",eq(claim,{taskId:"p196-r64-eight16-eightyfour-eightythree-native-46-2-2",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798294462395,status:"active",resultEventId:null,updatedAt:1798293562395}));
  check("claim strict constants",controller.includes('claim["updatedAt"] == 1798293562395 and claim["expiresAt"] == 1798294462395'));
  const recovered=json("FENCE_RECOVERY_DELTA.json");
  check("historical f1 recovery preserved",recovered.historical_expired_snapshot.fence===1&&eq(recovered.genuine_recovered_snapshot,claim)&&recovered.prepared_f1_core.was_activated===false&&recovered.prepared_f1_core.was_complete_native_candidate===false&&recovered.controller_literal_groups.length===3&&recovered.exact_controller_forward&&recovered.exact_controller_inverse);
  const contract=json("FINALIZATION_CONTRACT.json");
  check("root-only three-file finalization",contract.root_sole_activation_and_original_collection===true&&contract.historical_claim_snapshot_is_not_live_lease_claim===true&&eq(contract.review_descriptor_exact_fields,["file","sha256"])&&eq(contract.allowed_root_finalization.map(x=>x.path),["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json",pins.proposed_workflow]));
  const chain=json("CHAIN_EXECUTION_CONTRACT.json"),projection=json("PROJECTION_CONTRACT.json");
  check("six stages same guards",chain.ordered_stages.length===6&&chain.stop_on_first_failed_stage&&chain.cumulative_new_object_guard_after_every_stage&&chain.accepted_inputs_guard_after_every_stage===46&&chain.runtime_guard_after_every_stage===5151&&chain.accepted_old_source_compilations===0&&chain.accepted_old_object_replays===0);
  check("same projection caps and omissions",projection.expected_member_count===15&&Object.keys(projection.selected_members).length===15&&projection.deliberately_unexported_bootstrap_objects.length===3&&projection.aggregate_bytes===67108864&&projection.per_file_bytes===16777216&&chain.outer_job_minutes===240);
  for(const t of pins.targets){
    const suffix=t.module.replaceAll(".","/")+".lean";
    const selected=projection.selected_members["r64-eight16-eightyfour-eightythree-native/lean/"+suffix];
    check("projection exact new source "+t.module,eq(selected,{bytes:t.source_bytes,sha256:t.source_sha256}));
  }
  const original=json("original_failure/projection/projected_original/r64-eight16-eightyfour-eightythree-native/evidence/run.json");
  const originalLog=text("original_failure/projection/projected_original/r64-eight16-eightyfour-eightythree-native/evidence/OuterElevenTenEightSixteenEightyFourSupport.compile.log");
  check("original84 actual failure only",original.status==="failed"&&original.source_commit==="5519a10b27cb6bb6cbcd1d6722d4017c54c6b996"&&original.stages.length===1&&original.targets.length===0&&original.stages[0].stage==="compile"&&original.stages[0].returncode===1&&original.stages[0].module===pins.targets[0].module&&original.native_processes_started===1);
  check("original exact compile log",fingerprint(originalLog).bytes===1265&&fingerprint(originalLog).sha256==="ee13ed340fa8779ee8c295b30c442bb0293ae290bdb604e0ac4ff71714772381"&&original.stages[0].log_sha256===fingerprint(originalLog).sha256);
  const post=original.stages[0].postcheck;
  check("original46 runtime guards passed",post.status==="passed"&&post.accepted_import_count===46&&post.actual_link_count===46&&eq(post.new_object_hashes,{})&&eq(post.failures,[])&&eq(post.mode_failures,[])&&post.runtime.status==="passed"&&post.runtime.actual_entries===5151);
  const status=json("STATUS.json");
  check("original acquisition counters preserved",status.original_failure.original_log_spent===1&&status.original_failure.original_artifact_spent===0&&status.original_failure.source83_stages===0&&Object.values(status.author_actions).every(n=>n===0));
  check("original saved joblog whole identity",fingerprint(text("original_failure/joblog/ORIGINAL_JOB_LOG.txt")).bytes===920963&&fingerprint(text("original_failure/joblog/ORIGINAL_JOB_LOG.txt")).sha256==="a6631e12a4baf3618521d64c6723128fdd3c70358737a32ff0b77330e8b965dc");
  const manifest=json("SOURCE_MANIFEST.json"),binding=json("BODY_BINDINGS.json");
  const manifestExcluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
  const bindingExcluded=["BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
  check("source manifest exact domain",eq(manifest.excluded_self_and_later_metadata,manifestExcluded)&&eq(manifest.files.map(x=>x.path).sort(),recordList.filter(r=>!manifestExcluded.includes(r.path)).map(r=>r.path).sort()));
  for(const r of manifest.files)check("source manifest exact row "+r.path,match(records[r.path],r));
  check("body map exact domain",eq(binding.excluded,bindingExcluded)&&eq(binding.rows.map(x=>x.path).sort(),recordList.filter(r=>!bindingExcluded.includes(r.path)).map(r=>r.path).sort()));
  for(const r of binding.rows)check("body map exact row "+r.path,match(records[r.path],r));
  check("manifest pointer exact",binding.source_manifest_sha256===fingerprint(text("SOURCE_MANIFEST.json")).sha256);
  const delta=json("RETRY1_METADATA_DELTA.json");
  check("complete packet delta count",delta.original_count===1835&&delta.current_count===recordList.length&&delta.overwritten_originals.length===29&&delta.additions.length===93&&eq(delta.deletions,[])&&delta.active_workflow_changes===0);
  const baseNames=new Set(base.rows.map(x=>x.path));
  check("exact additions domain",eq(delta.additions.map(x=>x.path).sort(),recordList.filter(x=>!baseNames.has(x.path)).map(x=>x.path).sort()));
  const roles=json("AUTHOR_ROLES_AND_LIMITS.json");
  check("prior authorship disclosed",roles.author==="root/audit_existing"&&roles.author_data_checks_are_not_independent_approval===true&&roles.genuine_current_source_review==="24f60ca9eb3affa3b7cfe92ccdcb2be0d594eb58");
  return {schema:1,status:bad.length?"FAIL_AUTHOR_DATA_ONLY":"PASS_AUTHOR_DATA_ONLY_NOT_INDEPENDENT_APPROVAL",check_count:checks.length,failed:bad,checks,scope:pins.new_scope,actual_packet_files:recordList.length,held_complete_bodies:Object.keys(files).length,baseline_originals:base.rows.length,complete_map_is_data_not_execution:true,execution:{controller:0,project_helper:0,Python_AST:0,Lean:0,official_checker:0,finite_model:0,old_compile:0,old_replay:0,original_joblog:0,original_artifact:0,ref:0},qualification:"Authored DATA predicates only. Actual new immutable Git modes and every new authored full body receive separate publication readback. The old baseline reuses genuine independent root approval and exact original Git identities. Current independent controls approval remains pending."};
}
