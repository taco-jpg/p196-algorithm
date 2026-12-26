/* Pure DATA author verification. No controller/helper/Lean/model evaluation. */
function verifyEight84Eight83Gate(input) {
  const checks = [];
  const ck = (check, value) => checks.push({check, passed: value === true});
  const stable = value => JSON.stringify(value);
  const h = input.fingerprint;
  const files = input.files, rows = input.rows, pins = input.pins;
  const old = input.oldPins, oldManifest = input.oldManifest, manifest = input.manifest;
  const root = input.rootAdmission, original = input.originalRun, targets = pins.targets;
  ck("author check is DATA only", input.execution.controller === 0 && input.execution.helper === 0 &&
    input.execution.Lean === 0 && input.execution.model === 0 && input.execution.original_provider === 0 &&
    input.execution.ref === 0);
  ck("inactive exact native46/2/2/6", pins.enabled === false && stable(pins.new_scope) ===
    stable({accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
  ck("honest pending independent approval", JSON.parse(files["INDEPENDENT_CONTROL_REVIEW.json"]).status ===
    "PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW");
  ck("descriptor exactly file/sha256", stable(Object.keys(pins.control_review).sort()) ===
    stable(["file","sha256"]));
  ck("current source-freeze fence is not native fence", pins.native_task_fence === 1 &&
    input.claim.taskId === "p196-r64-eight16-eightyfour-eightythree-native-46-2-2" &&
    input.claim.agentNumber === 64 && input.claim.owner === "bowen" && input.claim.fence === 1);
  ck("genuine root original three-object admission", root.status ===
    "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT" &&
    root.accepted_by === "root64 /root" && root.subsequent_accepted_input_count === 46 &&
    root.independent_root_evidence.semantic_checks === 17375 &&
    root.independent_root_evidence.authority_checks === 38 && root.independent_root_evidence.failed_checks === 0);
  ck("root declaration admission objects exact", root.targets.length === 3 &&
    root.targets.every((r,i)=>r.object.sha256 === original.targets[i].object_sha256 &&
      r.source.sha256 === original.targets[i].source_sha256 &&
      r.audit.sha256 === original.targets[i].audit_sha256));
  ck("runtime and all process resources unchanged", stable(pins.runtime) === stable(old.runtime) &&
    stable(pins.limits) === stable(old.limits));
  ck("old source/object provider and authority fields exact", stable(manifest.imports.slice(0,43)) ===
    stable(oldManifest.imports) && stable(manifest.providers) === stable(oldManifest.providers) &&
    stable(manifest.authority) === stable(oldManifest.authority));
  ck("46 unique accepted modules", manifest.imports.length === 46 &&
    new Set(manifest.imports.map(r=>r.module)).size === 46);
  ck("five unknown old source modes retained", manifest.imports.slice(0,43).filter(r=>r.source.original_mode===null).length===5);
  ck("four unknown old object modes retained", manifest.imports.slice(0,43).filter(r=>r.object.original_mode===null).length===4);
  const inverseManifest = JSON.parse(stable(manifest));
  delete inverseManifest.chain3_extension_authority;
  inverseManifest.imports = inverseManifest.imports.slice(0,43);
  inverseManifest.accepted_roots = oldManifest.accepted_roots;
  inverseManifest.purpose = oldManifest.purpose;
  ck("whole original43 manifest inverse", stable(inverseManifest)===stable(oldManifest));
  const baseline = Object.values(rows).filter(r=>r.path.startsWith("original43/"));
  ck("all1572 original packet paths preserved", baseline.length===1572);
  for (const row of baseline) {
    const name=row.path.slice(11), expected=input.baselineTree.find(r=>r.path===name);
    ck("original Git/mode/size "+name, !!expected && expected.sha===row.git_blob_sha1 &&
      expected.mode===row.mode && expected.size===row.bytes);
    ck("original exact pin "+name, row.sha256===(name==="gate_pins.json" ?
      input.originalPinsSha256 : old.files[name]));
  }
  for(const [name,body] of Object.entries(files)) {
    if (!rows[name]) continue;
    const identity=h(body), row=rows[name];
    ck("complete retained/authored UTF8 body "+name, identity.bytes===row.bytes &&
      identity.sha256===row.sha256 && identity.git_blob_sha1===row.git_blob_sha1 && row.mode==="100644");
  }
  for(const [name,row] of Object.entries(rows)) {
    ck("safe exact regular Git binding "+name, name===row.path && !name.startsWith("/") &&
      !name.split("/").includes("..") && !name.includes("\\") && row.mode==="100644" &&
      Number.isInteger(row.bytes) && row.bytes>=0 && /^[0-9a-f]{64}$/.test(row.sha256) &&
      /^[0-9a-f]{40}$/.test(row.git_blob_sha1));
  }
  for(const name of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]) {
    ck("unchanged complete helper "+name,h(files[name]).sha256===old.files[name]);
  }
  const current=files["run_gate.py"];
  const stage=current.slice(current.indexOf("        def stage("),current.indexOf('        need(len(record["targets"])'));
  ck("whole3921 native stage loop exact",stage===input.oldStage &&
    h(stage).bytes===3921 && h(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  for(const item of [
    'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"',
    'if result["mode_failures"]:\n            result["status"] = "failed"',
    'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'
  ]) ck("all preservation status propagates "+item.split("\n")[0],current.includes(item));
  ck("archived metadata validator only",current.includes("old.validate_original_authority(") &&
    !current.includes("old.main(") && !current.includes("old.preflight(") &&
    !current.includes("old.restore_accepted_imports("));
  for(const [i,target] of targets.entries()){
    const review=input.sourceReviews[i], source=files[target.source_file], audit=files[target.audit_file];
    const marker="theorem "+target.endpoints[0].split(".").at(-1);
    ck("target"+i+" source/audit exact",h(source).sha256===target.source_sha256 &&
      h(audit).sha256===target.audit_sha256 && h(source).bytes===target.source_bytes &&
      h(audit).bytes===target.audit_bytes);
    ck("target"+i+" genuine independent source receipt",review.status==="PASS_UNCOMPILED" &&
      review.original_binders===17 && review.original_premises===14 &&
      review.endpoint===target.endpoints[0] && review.module===target.module);
    ck("target"+i+" exact full original source type",source.split(marker)[1].split(" := by")[0]===
      review.complete_source_type);
    ck("target"+i+" exact full literal audit",audit.split("\nexample")[1].split(" :=")[0]===
      review.complete_literal_audit_type);
    ck("target"+i+" exact single audit import",target.audit_imports.length===1 &&
      target.audit_imports[0]===target.module);
  }
  const closure=JSON.parse(files["EXACT_SOURCE_CLOSURE.json"]);
  ck("exact current48/84/5 source closure",closure.accepted_inputs===46 && closure.pending_inputs===0 &&
    closure.new_modules===2 && closure.endpoints===2 && closure.native_stages===6 &&
    closure.nodes.length===48 && closure.project_edges.length===84 && closure.standard_edges.length===5);
  const available=new Set(manifest.imports.map(r=>r.module));
  for(const target of targets){ck("ordered new dependency "+target.module,!available.has(target.module)&&
    target.source_imports.every(x=>available.has(x)));available.add(target.module);}
  ck("original nine stages unchanged and successful",original.stages.length===9 &&
    original.stages.every(r=>r.status==="passed"&&r.returncode===0));
  const expected={};
  for(const [i,target] of original.targets.entries()){
    expected[target.module.replaceAll(".","/")+".olean"]=target.object_sha256;
    for(const st of original.stages.slice(3*i,3*i+3)){
      ck("actual accepted original cumulative object "+target.module+" "+st.stage,
        stable(st.postcheck.new_object_hashes)===stable(expected));
      ck("actual original43/runtime guard "+target.module+" "+st.stage,
        st.postcheck.status==="passed"&&st.postcheck.restored_objects.status==="passed"&&
        st.postcheck.accepted_import_count===43&&st.postcheck.actual_link_count===43&&
        st.postcheck.runtime.status==="passed"&&st.postcheck.runtime.actual_entries===5151);
    }
  }
  ck("strict-prefix failure and missing original console stay qualified",
    root.complete_original_archives.original_snapshot_failed.length===1 &&
    root.audit_prefix_qualification.exception_count===2 &&
    root.original_run.original_joblog_bytes_received===0 &&
    root.original_run.spent_original_native_joblogs===1);
  const transport=JSON.parse(files["CACHE_CHAIN3_TRANSPORT.json"]);
  ck("exact six accepted payloads",transport.files.length===6&&
    stable(transport.files.map(r=>[r.manifest_index,r.role]))===
    stable([43,44,45].flatMap(i=>[[i,"source"],[i,"object"]])));
  for(const row of transport.files){
    ck("same original provider "+row.module+" "+row.role,
      stable(row.provider)===stable(manifest.imports[row.manifest_index][row.role]));
    ck("complete saved original transport "+row.module+" "+row.role,
      rows[row.packet_file].sha256===row.provider.sha256 &&
      rows[row.packet_file].git_blob_sha1===row.provider.git_blob &&
      rows[row.packet_file].bytes===row.provider.bytes && row.provider.original_mode===420);
  }
  const preseed=files["preseed_chain.py"];
  ck("DATA preseed has no process or network import",!/\b(?:subprocess|urllib|requests|socket|importlib)\b/.test(preseed));
  ck("exclusive nonfollowing DATA writes",preseed.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW") &&
    preseed.includes("fd = os.open(target, flags, 0o444)")&&preseed.includes('with os.fdopen(fd, "wb") as output:'));
  ck("no pathname overwrite or deletion",!/(?:os\.unlink|os\.replace|shutil\.|\.unlink\(|\.write_text\(|target\.open\(["']w)/.test(preseed));
  const workflow=files["WORKFLOW.yml"];
  ck("exact current bootstrap schema",workflow.includes("pins.get('schema')!='"+pins.schema+"'"));
  ck("240minute outer and64MiB aggregate preserved",workflow.includes("timeout-minutes: 240")&&
    workflow.includes("if total>64*1024*1024:"));
  ck("only three historical raw objects omitted from bootstrap",Object.keys(rows).filter(x=>x.endsWith(".olean")).length===3);
  ck("exact15 new projection paths",Object.keys(input.projection).length===15);
  for(const [name,current,baseline] of [
    ["CONTROLLER_DELTA.json",files["run_gate.py"],input.oldController],
    ["WORKFLOW_DELTA.json",files["WORKFLOW.yml"],input.oldWorkflow]
  ]){
    const delta=JSON.parse(files[name]);let forward=baseline;
    for(const group of delta.groups){
      ck(name+" unique measured forward "+group.label,forward.split(group.before).length-1===group.occurrences);
      forward=forward.split(group.before).join(group.after);
    }
    ck(name+" whole forward",forward===current);let inverse=current;
    for(const group of [...delta.groups].reverse()){
      ck(name+" unique measured inverse "+group.label,inverse.split(group.after).length-1===group.occurrences);
      inverse=inverse.split(group.after).join(group.before);
    }
    ck(name+" whole inverse",inverse===baseline);
  }
  const config=JSON.parse(files["CONFIG_DELTA.json"]);
  let q=JSON.parse(stable(config.original_nonfiles));
  for(const g of config.groups){if(g.operation==="remove")delete q[g.key];else q[g.key]=g.after;}
  const sorted=x=>stable(Object.keys(x).sort().map(k=>[k,x[k]]));
  ck("configuration complete forward",sorted(q)===sorted(config.current_nonfiles));
  for(const g of [...config.groups].reverse()){if(g.operation==="add")delete q[g.key];else q[g.key]=g.before;}
  ck("configuration complete inverse",sorted(q)===sorted(config.original_nonfiles));
  return {schema:1,status:checks.every(r=>r.passed)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA",
    check_count:checks.length,failed:checks.filter(r=>!r.passed),checks,
    execution:{controller:0,helper:0,Python_AST:0,Lean:0,model:0,original_provider:0,ref:0},
    independence:"Author DATA verification only; genuine current independent control review remains pending."};
}
