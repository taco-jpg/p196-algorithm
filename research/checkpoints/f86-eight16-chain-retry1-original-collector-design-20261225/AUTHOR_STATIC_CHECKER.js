"use strict";
function verifyCollectorPreparation(input, H) {
  const checks = [];
  function check(name, passed, detail) {
    checks.push({check:name,passed:!!passed,...(detail===undefined?{}:{detail})});
    if(!passed) throw new Error(name);
  }
  function equal(a,b) { return canonical(a)===canonical(b); }
  function canonical(v) {
    if(Array.isArray(v)) return "["+v.map(canonical).join(",")+"]";
    if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
    return JSON.stringify(v);
  }
  const files=input.files,cfg=input.config,target=JSON.parse(files["TARGET_BINDINGS.json"]);
  const source=files["collect_original.py"],workflow=files["WORKFLOW.yml"];
  check("inactive author contract",cfg.enabled===false && JSON.parse(files["INDEPENDENT_CONTROL_REVIEW.json"]).status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
  check("exact original identity",cfg.original.run_id===51934462967&&cfg.original.job_id===160570732168&&cfg.original.attempt===1&&cfg.original.head==="8846db7772af640235e7355e0a093a13a84d7059"&&cfg.original.artifact_id===17906607394&&cfg.original.workflow_id===469044700);
  check("outer prebinding",equal(cfg.original.outer,{bytes:20386088,sha256:"3f7403145831fd8864bab6979f3476381d9644e08ad6476df303e2091c19dd82"}));
  check("unknown original fields stay null",cfg.original.inner_expected===null&&Object.values(cfg.unknown_before_acquisition).every(x=>x===null)&&equal(target.unknown_original_identity_fields,cfg.unknown_before_acquisition));
  check("one artifact and no log or proof",equal(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false})&&cfg.root_counters.new_artifact_requests_before_collector===0&&cfg.root_counters.new_joblog_requests_before_collector===1);
  check("review descriptor exactly two fields",equal(Object.keys(cfg.review).sort(),["file","sha256"]));
  const failure=JSON.parse(files["authority/ORIGINAL_LOG_ACQUISITION_FAILURE.json"]);
  const run=JSON.parse(files["authority/ROOT_ACTUAL_RUN.json"]);
  const job=JSON.parse(files["authority/ROOT_ACTUAL_JOBS.json"]).jobs[0];
  const artifact=JSON.parse(files["authority/ROOT_ARTIFACT_METADATA.json"]).artifacts[0];
  check("actual spent log failure",failure.run===cfg.original.run_id&&failure.job===cfg.original.job_id&&failure.original_job_log_requests===1&&failure.original_log_bytes_received===false&&failure.retry_permitted===false&&failure.actual_tool_error.includes("Transport closed"));
  check("actual full run metadata",run.id===cfg.original.run_id&&run.head_sha===cfg.original.head&&run.workflow_id===469044700&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success"&&run.head_branch===cfg.original.branch);
  check("actual compact job metadata",job.id===cfg.original.job_id&&job.run_id===cfg.original.run_id&&job.conclusion==="success"&&job.status==="completed"&&job.steps.length===9&&job.steps.every(r=>r.status==="completed"&&r.conclusion==="success"));
  check("actual artifact embedded metadata retained",equal(artifact,failure.original_artifact_metadata)&&artifact.id===cfg.original.artifact_id&&artifact.size_in_bytes===cfg.original.outer.bytes&&artifact.digest==="sha256:"+cfg.original.outer.sha256);
  check("no unavailable log body or projection file",!Object.keys(files).some(n=>n.startsWith("authority/")&&(n.includes("ORIGINAL_JOB_LOG")||n.includes("PROJECTED_"))));
  const baseSource=files["prior/tenth_r3/collect_original.py.txt"],baseWorkflow=files["prior/tenth_r3/WORKFLOW.yml.txt"],baseCfg=JSON.parse(files["prior/tenth_r3/INPUTS.json"]),baseReview=JSON.parse(files["prior/tenth_r3/INDEPENDENT_CONTROL_REVIEW.json"]);
  check("baseline genuine source approval",baseReview.status==="PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&baseReview.approved_code_sha256["collect_original.py"]===H.pins(baseSource).sha256&&baseReview.approved_immutable_input_sha256["WORKFLOW.yml"]===H.pins(baseWorkflow).sha256);
  const baseProjection=Object.fromEntries(Object.entries(baseCfg).filter(([k])=>k!=="enabled"&&k!=="review"));
  check("baseline genuine full input projection",H.pins(canonical(baseProjection)).sha256===baseReview.approved_input_projection_sha256);
  const delta=JSON.parse(files["SOURCE_AND_WORKFLOW_DELTA.json"]);
  function apply(text,groups,inverse) {
    for(const group of (inverse?[...groups].reverse():groups)) {
      const old=inverse?group.after:group.before,next=inverse?group.before:group.after;
      const offsets=inverse?group.after_offsets:group.before_offsets;
      check("delta occurrence count: "+group.label,offsets.length===group.count);
      for(const x of [...offsets].reverse()) {
        check("exact delta span: "+group.label,text.slice(x,x+old.length)===old);
        text=text.slice(0,x)+next+text.slice(x+old.length);
      }
    }
    return text;
  }
  check("whole collector forward inverse",apply(baseSource,delta.collector_groups,false)===source&&apply(source,delta.collector_groups,true)===baseSource);
  check("whole workflow forward inverse",apply(baseWorkflow,delta.workflow_groups,false)===workflow&&apply(workflow,delta.workflow_groups,true)===baseWorkflow);
  function between(text,start,end) {const a=text.indexOf(start),b=text.indexOf(end,a);if(a<0||b<0)throw Error(start);return text.slice(a,b);}
  for(const [start,end] of [["def archive_inventory(","def bounded_member("],["def bounded_member(","def runtime_guard("],["def runtime_guard(","def projection_from_saved_root_log("],["def publish_custody(","def main("]]) {
    const endNow=end==="def projection_from_saved_root_log("?"def verify_missing_original_log(":end;
    check("unchanged DATA routine "+start,between(baseSource,start,end)===between(source,start,endNow));
  }
  check("original one-shot transfer body unchanged except truthful label",between(source,"    def download_original_once(","def preflight(").replaceAll("p196-eight16-chain-data-custody","p196-tenth44-data-custody")===between(baseSource,"    def download_original_once(","def preflight("));
  check("exclusive acquisition latch before original GET",source.indexOf('with latch.open("xb")')<source.indexOf('url = API + "/actions/artifacts/"')&&source.includes('NETWORK["original_artifact_requests"] = 1')&&source.includes("os.fsync(stream.fileno())"));
  check("no proof or archived execution imports",!/^import (subprocess|importlib|runpy|ctypes|pickle)/m.test(source)&&!/\b(eval|exec|compile|__import__)\s*\(/.test(source));
  check("original endpoints constrained",source.includes('ORIGINAL_RUN = 51934462967')&&source.includes('ORIGINAL_ARTIFACT = 17906607394')&&!source.includes("/logs"));
  check("unknown identity computation and no saved-console comparator",source.includes('def verify_missing_original_log(')&&!source.includes('projection_from_saved_root_log')&&!source.includes('PROJECTED_RUN.json')&&source.includes('cfg["original"]["inner_expected"] is None'));
  check("nine ordered stages and cumulative original objects",source.includes('run["native_processes_started"] == run["native_launch_attempts"] == 9')&&source.includes('guard["new_object_hashes"] == original_objects')&&source.includes('stage = run["stages"][3 * index + offset]'));
  check("all raw source audit object and logs selected",source.includes("selected_names.update(object_names)")&&source.includes('selected_names.add(native_prefix + "lean/"')&&source.includes('selected_names.add(native_prefix + "lean/Audits/"'));
  check("later independent review mandatory",source.includes('"subsequent_independent_full_review_required": True')&&source.includes('"native_acceptance": None')&&source.includes('"old_physical_roots_rehashed": False'));
  check("workflow retains first attempt and exact finalization delta",workflow.includes("github.run_attempt == 1")&&workflow.includes('parents[1:] == [review["candidate"]["commit"]]')&&workflow.includes('delta == expected')&&workflow.includes("PASS_EIGHT16_CHAIN_R1_ORIGINAL_DATA_COLLECTOR_INACTIVE"));
  check("fixed unchanged DATA bounds",equal(cfg.bounds,baseCfg.bounds));
  const actualPins=JSON.parse(files["authority/TARGET_ACTUAL_PINS.json"]),review=JSON.parse(files["authority/TARGET_CONTROL_REVIEW.json"]),bootstrap=target.bootstrap_files;
  check("genuine original scope",equal(target.scope,{accepted_inputs:43,new_modules:3,new_endpoints:3,native_stages:9})&&equal(actualPins.new_scope,target.scope)&&equal(review.approved_scope,target.scope));
  check("exact current bootstrap tree",bootstrap.length===1572&&H.treeFromFiles(bootstrap).sha===target.packet_tree&&target.packet_tree==="86fcf12bffd36ac8e2e525f961197d8672948644");
  check("exact current enabled pins",actualPins.enabled===true&&H.pins(files["authority/TARGET_ACTUAL_PINS.json"]).sha256===target.pins_sha256&&Object.keys(actualPins.files).length===1571);
  const approved=Object.fromEntries(Object.entries(actualPins.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"));
  check("genuine current1570 approval map",Object.keys(approved).length===1570&&equal(approved,review.approved_immutable_input_sha256)&&equal(review.approved_limits,target.limits));
  check("genuine current control body pin",actualPins.control_review.sha256===H.pins(files["authority/TARGET_CONTROL_REVIEW.json"]).sha256&&target.control_review.sha256===actualPins.control_review.sha256);
  for(const row of bootstrap) {
    check("bootstrap regular mode and complete identity: "+row.path,row.mode==="100644"&&Number.isSafeInteger(row.bytes)&&row.bytes>=0&&/^[0-9a-f]{40}$/.test(row.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(row.sha256));
    check("bootstrap original pin: "+row.path,row.path==="gate_pins.json"?row.sha256===target.pins_sha256:actualPins.files[row.path]===row.sha256);
  }
  const codeFiles={"run_gate.py":"TARGET_ACTUAL_CONTROLLER.py.txt","runtime_helpers.py":"TARGET_HELPER_TEXT.py.txt","restore_imports.py":"TARGET_RESTORER_TEXT.py.txt","consumer_runtime_hydrate.py":"TARGET_HYDRATOR_TEXT.py.txt"};
  for(const [name,dest] of Object.entries(codeFiles))check("whole genuine native code binding "+name,H.pins(files["authority/"+dest]).sha256===review.approved_code_sha256[name]);
  for(let i=0;i<3;i++) {
    const t=target.targets[i],e=target.endpoints[i],s=files[t.authority_source_file],a=files[t.authority_audit_file];
    check("exact target order "+i,e.module===t.module&&e.endpoint===t.endpoints[0]&&t.module===actualPins.targets[i].module);
    check("whole source identity "+i,H.pins(s).sha256===t.source_sha256&&H.pins(s).bytes===t.source_bytes);
    check("whole audit identity "+i,H.pins(a).sha256===t.audit_sha256&&H.pins(a).bytes===t.audit_bytes);
    check("full original17/14 type and literal audit "+i,e.original_binders===17&&e.original_premises===14&&s.includes("theorem "+e.endpoint.split(".").pop()+e.literal_type+" := by")&&a.includes(e.audit_literal_type));
    check("literal type hashes "+i,H.pins(e.literal_type).sha256===e.literal_type_sha256&&H.pins(e.audit_literal_type).sha256===e.audit_literal_type_sha256);
  }
  const imported=JSON.parse(files["authority/TARGET_ACCEPTED_IMPORTS.json"]);
  check("original43 unchanged input count",imported.imports.length===43&&new Set(imported.imports.map(r=>r.module)).size===43);
  const graph=Object.fromEntries([...imported.imports.map(r=>[r.module,r.imports]),...target.targets.map(t=>[t.module,t.source_imports])]);
  check("exact46-node source graph",equal(graph,target.source_graph)&&Object.keys(graph).length===46);
  const runtime=JSON.parse(files["authority/TARGET_RUNTIME_MANIFEST.json"]);
  check("exact runtime authority",H.pins(files["authority/TARGET_RUNTIME_MANIFEST.json"]).sha256===target.runtime.inventory.sha256&&equal(actualPins.runtime,target.runtime));
  check("runtime historical unknown modes",runtime.files.length===5145&&runtime.files.filter(r=>r.type==="file").length===4672&&runtime.files.filter(r=>r.type==="directory").length===461&&runtime.files.filter(r=>r.type==="symlink").length===12&&runtime.files.filter(r=>r.type==="symlink").every(r=>!Object.hasOwn(r,"mode")));
  for(const spec of Object.values(cfg.original.terminal_metadata_files))check("complete terminal authority "+spec.file,H.pins(files[spec.file]).sha256===spec.sha256&&H.pins(files[spec.file]).bytes===spec.bytes);
  check("all full packet paths safe",Object.keys(files).every(n=>!n.startsWith("/")&&!n.includes("\\")&&!n.split("/").some(p=>["",".",".."].includes(p)||p.toUpperCase()==="TRANSFER_PRIVATE.JSON")));
  return {schema:1,status:"PASS_AUTHOR_DATA_PREPARATION_CHECKS",checks,passed:checks.length,failed:[],scope:"Actual text/DATA binding and exact inverses before final report/manifest/INPUTS seal; no Python AST, collector or archived native execution.",current_collector_execution:0,Python_AST:0,native_processes:0,model_evaluations:0,original_endpoint_requests:0,ref_updates:0};
}
