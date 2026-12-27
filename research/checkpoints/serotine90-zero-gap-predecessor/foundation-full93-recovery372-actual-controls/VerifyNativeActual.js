/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyFoundationFull93Actual(input, U) {
  const require = (v, m) => { if (!v) throw Error(m); };
  const own = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
  const obj = v => v && typeof v === "object" && !Array.isArray(v);
  const same = (a, b, m) => require(U.equalLosslessValues(a, b), m);
  const keys = (a, expected, m) => same(Object.keys(a).sort(), [...expected].sort(), m);
  const checks = [];
  const pass = name => checks.push(name);
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const pin = r => {
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes >= 0 &&
      typeof r.sha256 === "string" && /^[0-9a-f]{64}$/.test(r.sha256), "Invalid byte record");
    const git = r.git_blob || r.computed_git_blob;
    require(hex40(git), "Byte record lacks exact Git identity");
    if (r.git_blob && r.computed_git_blob) require(r.git_blob === r.computed_git_blob, "Conflicting Git aliases");
    return {bytes:r.bytes, sha256:r.sha256, computed_git_blob:git};
  };
  const pinned = (actual, expected, label) => U.assertIdentity(pin(actual), pin(expected), label);
  const safeAbs = (p, label) => require(typeof p === "string" && p.startsWith("/") &&
    !p.endsWith("/") && !p.includes("\\") && p.split("/").slice(1).every(x => x && x !== "." && x !== ".."),
    "Unbound/unsafe absolute " + label);
  const hashText = (body, record, label) => {
    require(typeof body === "string", "Missing original text: " + label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(body, U.LIMITS.logical_record_bytes)), pin(record), label);
    return U.parseLosslessJSON(body);
  };
  const numericLexeme = x => {
    if (typeof x === "number") {
      require(Number.isSafeInteger(x) && !Object.is(x, -0), "Untagged rounded numeric value");
      return String(x);
    }
    require(obj(x) && typeof x[U.NUMBER_TAG] === "string" && typeof x.source === "string", "Missing lossless number token");
    return x.source;
  };
  const ratio = x => {
    const text = numericLexeme(x);
    require(text.length <= 128, "Timing token exceeds bounded verifier format");
    const m = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(text);
    require(m, "Invalid timing token");
    const exponent = Number(m[4] || "0") - (m[3] || "").length;
    require(Number.isSafeInteger(exponent) && Math.abs(exponent) <= 128, "Timing exponent bound");
    let n = BigInt(m[2] + (m[3] || ""));
    if (m[1]) n = -n;
    return exponent >= 0 ? [n * 10n ** BigInt(exponent), 1n] : [n, 10n ** BigInt(-exponent)];
  };
  const cmp = (a, b) => { const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1]; return d<0n?-1:d>0n?1:0; };
  const between = (x, lo, hi, label, strictLo=false, strictHi=false) =>
    require((strictLo ? cmp(x,lo)>0 : cmp(x,lo)>=0) && (strictHi ? cmp(x,hi)<0 : cmp(x,hi)<=0),
      "Numeric bound: " + label);
  const fingerprint = (r, label, maximum=536870912) => {
    keys(r, ["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"], label+" fingerprint fields");
    pin(r);
    require(r.bytes === r.size && r.bytes <= maximum, label+" size");
    for (const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])
      require(/^\d+$/.test(numericLexeme(r[k])), label+" nonnegative exact "+k);
    require(Number.isSafeInteger(r.mode) && (r.mode & 0o170000) === 0o100000, label+" regular mode");
    return r;
  };
  require(obj(input) && input.schema === "p196-foundation-full93-actual-input-v1", "Wrong full93 actual input schema");
  require(obj(input.fixed_scope), "Missing fixed scope");
  pinned(input.fixed_scope.record, {bytes:99219,git_blob:"7e1852c933a6c9db6e76d712cbcadd9e88443432",sha256:"ac6d7c0f94d047098aaa48cb66644e1239b93d08db250052ff746a9e8dacddac"}, "frozen full93 scope");
  const scope = hashText(input.fixed_scope.body,input.fixed_scope.record,"fixed full93 scope").value;
  const targets=scope.targets;
  require(scope.schema==="p196-compact25-foundation-full93-spec-v1"&&targets.length===2&&scope.counts.fresh_modules===2&&scope.counts.new_full_endpoints===3&&scope.counts.explicit_arguments===93&&scope.counts.native_stages===6,"Exact two-module three-endpoint full93 scope");
  same(targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]],"Complete full24 then full25/full44 interfaces");
  same(targets.map(r=>r.module),["P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction","P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"],"Exact ordered new Foundation consumers");
  same(targets.map(r=>r.endpoints.length),[1,2],"One then two qualified endpoints");
  require(scope.counts.initial_context_files===64&&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66,"Exact25/60 plus four inputs and two new objects");
  for(const row of targets){
    const fixed=scope.fixed_input_files.find(x=>x.path===row.source.path);
    require(fixed,"Missing fixed selected source");pinned(fixed.record,row.source,"Fixed/selected source identity");
    require(!scope.parent_contract.modules.includes(row.module),"Accepted source cannot be a fresh target");
    same(row.imports,["P196.Foundations.LychrelDigitSums"],"Foundation-only direct imports");
    same(row.source_axiom_endpoints,row.endpoints,"Every source endpoint is queried");
    same(row.audit_axiom_endpoints,row.endpoints,"Every imported audit endpoint is queried");
    require(row.audit_examples===row.endpoints.length&&row.supplemental_explicit_arguments===0&&row.supplemental_statements.length===0,"Exact complete primary calls without supplemental examples");
  }
  const prior=scope.prior_native_costs,budget=scope.native_group_caps;
  require(obj(prior)&&obj(budget),"Missing full93 finite group budget");
  same(budget,{wall_seconds:1200,cpu_seconds:1200},"Full93 cumulative group caps");
  same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0},"No prior full93 native attempt or debit");
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"Unchanged recorded nominal aggregate limits");
  const availableGroupWall=budget.wall_seconds-prior.wall_seconds;
  const availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;
  const checkPriorReceipt=(r,label)=>{
    same(r.native_group_caps,budget,label+" exact full93 group caps");
    same(r.prior_native_costs,prior,label+" exact zero previous attempt debit");
  };
  require(obj(input.fixed_binding_template),"Missing exact inactive native template");
  pinned(input.fixed_binding_template.record,{bytes:2872,git_blob:"b7835502248a22725001c504a094659da27df04d",sha256:"70acedcd36f380c0d9fdcb94022251a7522e4bc3fe56b276cb9498586628f812"},"Fixed full93 inactive template");
  const inactive=hashText(input.fixed_binding_template.body,input.fixed_binding_template.record,"Fixed native template").value;
  const e = input.external_expected;
  require(obj(e), "Missing mandatory external expected host/execution/binding authority");
  for (const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record"]) pin(e[k]);
  for (const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])
    require(hex40(e[k]), "Unbound external "+k);
  for (const k of ["run_id","job_id"]) require(Number.isSafeInteger(e[k]) && e[k] > 0, "Unbound external "+k);
  require(e.attempt === 1 && ["SUCCESS","FAILURE"].includes(e.terminal_outcome), "Unbound attempt/terminal outcome");
  require(e.run_id!==scope.admitted_parent.run_id&&e.job_id!==scope.admitted_parent.job_id&&e.source_commit!==scope.admitted_parent.source_commit,"Accepted317 originals cannot be current full93 output");
  for (const k of ["workflow_name","job_name","os_defpath"])
    require(typeof e[k] === "string" && e[k].length > 0, "Unbound external "+k);
  safeAbs(e.runner_temp, "runner_temp");
  require(obj(e.root_component_binding) && obj(e.effective_component_binding), "Missing both actual component bindings");
  const root = hashText(e.root_component_binding.body,e.root_component_binding.record,"original Root component binding").value;
  const binding = hashText(e.effective_component_binding.body,e.effective_component_binding.record,"effective component binding").value;
  const execution = ["source_commit","base_commit","run_id","job_id","attempt"];
  for (const k of [...execution,"workflow_name","job_name"]) {
    same(root[k],e[k],"External/Root binding "+k); same(binding[k],e[k],"External/effective binding "+k);
  }
  require(root.schema==="p196-compact25-foundation-full93-run-binding-v1"&&
    root.state==="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_FOUNDATION_FULL93"&&
    root.supplier_mode==="RESTORE_ACCEPTED25_BUILD_FOUNDATION_FULL93"&&root.provider_requests_by_component===0,
    "Inactive or wrong full93 binding");
  require(hex40(root.root_input_review),"Missing Root input review");
  same(root.root_input_review,e.host_source_review,"Same actual Root host source review");
  pinned(root.controller_record,{bytes:50795,git_blob:"a02502cb75274abeedab9f8bde82592fed8675a0",sha256:"8f7924158fcea3b158fc49afed9fc7207732f479b6054e8d81365bbe06471afa"},"Selected full93 controller");
  pinned(root.scope_record,input.fixed_scope.record,"Bound full93 scope");
  same(root.parent,scope.admitted_parent,"Historical317 base25 authority");
  keys(root,Object.keys(inactive),"Exact fixed full93 binding fields");
  const dynamic=new Set(["state","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","compact_parent","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"]);
  for(const k of Object.keys(inactive))if(!dynamic.has(k))same(root[k],inactive[k],"Literal inactive-template field "+k);
  for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])require(root[k]===null,"Original binding preserves three unmaterialized fields "+k);
  require(obj(e.compact_parent_expected),"Missing externally authenticated exact compact25 authority");
  same(root.compact_parent,e.compact_parent_expected,"Externally authenticated exact compact320 descriptor");
  pass("Exact admitted25 authority; no later parent-output objects are imported into the restored base context");

  keys(binding,Object.keys(root),"Only original component binding fields");
  for (const k of Object.keys(root)) if (!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))
    same(binding[k],root[k],"Only actual materialization path substitution: "+k);
  require(binding.input_root === e.runner_temp+"/"+scope.paths.input_directory &&
    binding.runtime_root === e.runner_temp+"/"+scope.paths.runtime_directory &&
    binding.whole_current_carrier_custody === root.whole_compact_carrier_custody,"Effective materialization binding");
  safeAbs(binding.whole_current_carrier_custody,"whole compact path");
  require(binding.whole_current_carrier_custody.startsWith(e.runner_temp+"/"),"Compact outside actual runner storage");
  const compact = root.compact_parent;
  require(obj(compact) && compact.status === "ROOT_AUTHENTICATED_COMPACT25_CUSTODY" &&
    Number.isSafeInteger(compact.artifact_id) && compact.artifact_id > 0 &&
    Number.isSafeInteger(compact.run_id) && compact.run_id > 0 &&
    Number.isSafeInteger(compact.job_id) && compact.job_id > 0 && compact.attempt === 1,"Unbound compact authority");
  for (const k of ["source_commit","base_commit","root_custody_review"]) require(hex40(compact[k]),"Compact "+k);
  pin(compact.primary_binding_record);
  if (compact.selection_record !== null) pin(compact.selection_record);
  for (const r of [compact.archive_record,compact.primary_archive_record])
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes > 0 && /^[0-9a-f]{64}$/.test(r.sha256),"Compact/full archive pin");
  require(Number.isSafeInteger(compact.selected_files) && compact.selected_files > 0 && compact.selected_files < scope.preparation_limits.selected_file_limit &&
    Number.isSafeInteger(compact.archive_files) && Number.isSafeInteger(compact.primary_artifact_id) &&
    compact.archive_files === compact.selected_files+1 && compact.artifact_id !== root.parent.artifact_id &&
    compact.source_commit !== e.source_commit && compact.primary_artifact_id > 0 &&
    compact.primary_artifact_id !== compact.artifact_id &&
    compact.selection_identity_mode === scope.compact_producer.selection_identity_resolution &&
    compact.source_compiles_claimed === 0 && compact.new_mathematical_credit === 0 &&
    compact.interoperability_success_required === false,"Compact source/count/credit boundary");
  pass("Mandatory external host/execution provenance and both actual component bindings");
  const stageRows=[],names=["compiler-before-native"];
  for(let i=0;i<targets.length;i++)for(let k=0;k<3;k++){
    const number=3*i+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
    stageRows.push({number,kind,name,row:targets[i],target_index:i});names.push(name);
  }
  names.push("compiler-after-native");
  const stageNames=stageRows.map(s=>s.name),byStage=Object.fromEntries(stageRows.map(s=>[s.name,s]));
  const expectedSuccess=["foundation-full93-parent-validation.json"];
  for(const n of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("foundation-full93-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===49&&new Set(expectedSuccess).size===49,"Exact49 full93 original member set");
  require(obj(input.raw_files) && obj(e.raw_file_records), "Missing actual original file map");
  keys(input.raw_files,Object.keys(e.raw_file_records),"Original file map/external decoder equality");
  const raw = {}, values = {}, analyses = {};
  for (const [name, item] of Object.entries(input.raw_files)) {
    require(expectedSuccess.includes(name), "Unexpected component raw member: "+name);
    require(obj(item),"Missing original file wrapper");
    pinned(item.record,e.raw_file_records[name],name+" external decoded pin");
    const p=pin(item.record), max=name.endsWith(".bin")?16777216:8388608;
    require(p.bytes <= max,name+" byte limit");
    let bytes;
    if (own(item,"base64")) {
      require(!own(item,"parts"),"Ambiguous original transport");
      bytes=U.decodeCanonicalBase64(item.base64);
    } else {
      require(Array.isArray(item.parts) && item.parts.length <= 512,"Missing bounded canonical original parts");
      require(p.bytes===0 ? item.parts.length===0 : item.parts.length>0,"Empty original part convention");
      bytes=new Uint8Array(p.bytes); let offset=0;
      for (const part of item.parts) {
        require(part.offset===offset,"Original part offset/gap");
        const piece=U.decodeCanonicalBase64(part.base64);
        U.assertIdentity(U.rawIdentity(piece),pin(part.record),"Original part");
        require(piece.length>0 && piece.length<=32768 && offset+piece.length<=p.bytes,"Original part bounds");
        bytes.set(piece,offset); offset+=piece.length;
      }
      require(offset===p.bytes,"Incomplete original parts");
    }
    U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes");
    raw[name]=bytes;
    if (name.endsWith(".json")) {
      const a=U.parseLosslessJSON(U.utf8Decode(bytes)); analyses[name]=a;
      values[name]=a.value;
    }
  }
  const missingSuccess=expectedSuccess.filter(n=>!own(raw,n));
  require(Object.keys(raw).length<=49,"Full93 native raw file bound");
  if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,"Successful output lacks exact49 raw originals: "+missingSuccess.join(","));
  pass("Authenticated whole raw bytes; decimal and large-integer tokens parsed losslessly");
  const needJSON = name => { require(own(values,name),"Missing raw JSON: "+name); return values[name]; };
  const rawPin = name => { require(own(raw,name),"Missing raw bytes: "+name); return U.rawIdentity(raw[name]); };
  const sameExecution = (r,label) => { for (const k of execution) same(r[k],e[k],label+" "+k); };
  const cwd=e.runner_temp+"/p196-original18-standalone/context";
  const runtime=binding.runtime_root, lean=runtime+"/"+scope.runtime.lean_relative_path, checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={"compiler-before-native":[lean,"--version"],"compiler-after-native":[lean,"--version"]};
  for(const s of stageRows)commands[s.name]=s.kind==="compile"
    ?[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]
    :s.kind==="replay"?[checker,"-v",s.row.module]:[lean,...flags,"--root="+cwd,s.row.context_audit];
  let environment=null,affinity=null;
  function checkProcess(name, requirePass) {
    const prefix="stages/"+name+"/",start=needJSON(prefix+"started.json"),p=needJSON(prefix+"process-result.json");
    require(start.schema==="p196-original18-owned-stage-start-v1" && start.status==="STARTED" &&
      p.schema==="p196-original18-owned-stage-result-v1","Process schema "+name);
    keys(start,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],"Exact process-start fields");
    keys(p,[...Object.keys(start),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],"Exact process-result fields");
    require(start.raw_stdout==="stdout.bin" && start.raw_stderr==="stderr.bin","Exact stream names");
    for (const k of Object.keys(start)) if (!["schema","status"].includes(k)) same(p[k],start[k],name+" original start/result "+k);
    require(start.name===name && start.cwd===cwd && start.source_commit===e.source_commit,"Process identity "+name);
    same(start.command,commands[name],"Exact command "+name);
    const env=start.environment;
    require(obj(env) && env.LEAN_PATH===cwd && env.LEAN_SYSROOT===runtime+"/runtime/toolchain" &&
      env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath && env.LC_ALL==="C" &&
      env.LEAN_NUM_THREADS==="1" && env.KERNEL_REPLAY_JOBS==="1" && env.KERNEL_REPLAY_BATCH_SIZE==="1" &&
      env.TMPDIR===e.runner_temp,"Exact native environment "+name);
    keys(env,["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR",...(own(env,"RUNNER_TRACKING_ID")?["RUNNER_TRACKING_ID"]:[])],"Environment fields");
    if (environment===null) environment=env; else same(env,environment,"Unchanged environment");
    require(Array.isArray(start.cpu_affinity) && start.cpu_affinity.length===1 &&
      Number.isSafeInteger(start.cpu_affinity[0]) && start.cpu_affinity[0]>=0 &&
      start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true,"Finite resource controls "+name);
    if (affinity===null) affinity=start.cpu_affinity; else same(start.cpu_affinity,affinity,"One unchanged CPU");
    between(start.overall_remaining_seconds,0,availableGroupWall,"prior-inclusive cumulative wall remaining",true);
    between(start.cpu_remaining_seconds,1,availableGroupCPU,"prior-inclusive cumulative CPU remaining");
    const cap=name.startsWith("compiler-")?30:byStage[name].kind==="audit"?60:1800;
    require(cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0,"Exact process timeout min");
    require(cmp(p.elapsed_seconds,0)>=0,"Negative process elapsed");
    require(cmp(p.aggregate_wall_seconds,0)>=0,"Negative aggregate elapsed");
    for (const tail of ["stdout.bin","stderr.bin"]) {
      const k=tail==="stdout.bin"?"stdout":"stderr";
      if (p[k]!==null) { fingerprint(p[k],name+" "+k); pinned(p[k],rawPin(prefix+tail),name+" "+k+" raw join"); }
      else require(!own(raw,prefix+tail),"Null stream record conflicts with original");
    }
    const decodeClean = requirePass || p.status==="PASS";
    const out=decodeClean && own(raw,prefix+"stdout.bin")?U.utf8Decode(raw[prefix+"stdout.bin"]):null;
    const err=decodeClean && own(raw,prefix+"stderr.bin")?U.utf8Decode(raw[prefix+"stderr.bin"]):null;
    if (requirePass || p.status==="PASS") {
      require(p.status==="PASS" && p.returncode===0 && p.timed_out===false && p.interrupted_signal===null &&
        p.stream_limit_exceeded===false && p.raw_streams_complete===true &&
        p.residual_group_after_leader_exit===false && p.cleanup_error===null && p.failure===null &&
        p.warning_seen===false && out!==null && err!==null,"Clean successful process "+name);
      require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(out+"\n"+err),"Raw warning "+name);
    } else require(p.status==="FAILED","Unknown failed process status");
    pass("Actual process/command/streams/resources "+name);
    return p;
  }
  function printed(name,row) {
    const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]);
    const out={};
    for (const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)) {
      require(!own(out,m[1]),"Duplicate axiom endpoint");out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
    }
    for (const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)) {
      require(!own(out,m[1]),"Duplicate axiom-free endpoint");out[m[1]]=[];
    }
    keys(out,row.endpoints,"Exactly the qualified full93 target endpoints");
    for (const list of Object.values(out)) require(list.every(x=>scope.allowed_axioms.includes(x)),"Disallowed axiom");
    return out;
  }

  const attempted=stageNames.filter(n=>own(values,"stage-results/"+n+".json"));
  same(attempted,stageNames.slice(0,attempted.length),"Only the actual contiguous native prefix");
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-compact25-foundation-full93-attempt-v1","Attempt schema");
  sameExecution(attempt,"Attempt execution");
  checkPriorReceipt(attempt,"Attempt");
  if (own(values,"foundation-full93-acceptance.json"))
    checkPriorReceipt(needJSON("foundation-full93-acceptance.json"),"Acceptance");
  require(attempt.retained_prefix_native_runs===0 && attempt.provider_requests_by_component===0 &&
    attempt.canonical_ledger_written===false && attempt.partial_object_presence_is_not_acceptance===true &&
    Array.isArray(attempt.completed_stage_records) && Array.isArray(attempt.raw_export_errors),"Attempt zero-credit/custody fields");
  require(attempt.completed_stage_records.length===attempted.length,"Attempt/raw stage count");
  const observedProcesses={},observedCompilers={},stages={},stageInputs={};
  for (const name of names) {
    const prefix="stages/"+name+"/";
    if (own(values,prefix+"process-result.json")) {
      observedProcesses[name]=checkProcess(name,e.terminal_outcome==="SUCCESS");
    } else if (e.terminal_outcome==="SUCCESS") require(false,"Missing success process: "+name);
  }
  for (const phase of ["before-native","after-native"]) {
    const name="compiler-"+phase, path=name+".json";
    if (!own(values,path)) continue;
    const c=values[path],p=observedProcesses[name];
    require(p && p.status==="PASS" && c.schema==="p196-original18-exact-compiler-observation-v1" &&
      c.status==="EXACT_VERSION_PASSED" && c.phase===phase &&
      c.version===scope.runtime.expected_version && c.stderr_used_for_version===false,"Compiler observation "+phase);
    same(c.command,commands[name],"Compiler command");
    same(c.process,p,"Compiler original process");
    require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Strict stdout version");
    fingerprint(c.lean_identity,"compiler executable");
    require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Exact R95 Lean executable");
    observedCompilers[phase]=c;
  }
  for(const [i,name]of attempted.entries()){
    const sr=byStage[name],row=sr.row,kind=sr.kind,module=row.module;
    const r=needJSON("stage-results/"+name+".json"),si=needJSON("stage-inputs/"+name+".json"),p=observedProcesses[name];
    require(r.schema==="p196-original18-native-stage-v1"&&r.module===module&&r.kind===kind&&r.classification==="NEW_SOURCE"&&["PASS","FAILED"].includes(r.status),"Exact stage target/kind "+name);
    require(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null,"No stage canonical or synthetic credit "+name);
    same(r.command,commands[name],"Literal strict native command "+name);
    require(si.module===module&&si.classification==="NEW_SOURCE"&&si.full_interface_count===(kind==="audit"?row.endpoints.length:null)&&si.new_mathematical_credit===null,"Exact input full-interface count "+name);
    same(si.context_before,r.context_before,"Complete stage input/before epoch "+name);
    same(si.direct_dependency_objects,r.direct_dependency_objects,"Exact dependency epoch join "+name);
    keys(r.direct_dependency_objects,row.imports,"Exact direct imports "+name);
    for(const dep of row.imports)same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\./g,"/")+".olean"],"Actual same dependency object "+dep);
    same(si.source,r.context_before[row.context_source],"Stage source fingerprint "+name);
    pinned(si.source,row.source,"Selected unchanged or repaired source "+name);
    pinned(r.context_before[row.context_audit],row.audit,"Complete imported audit "+name);
    if(r.process!==null){require(p,"Embedded process has no separate genuine original");same(r.process,p,"Embedded/separate original process "+name);}
    if(r.status==="PASS"){
      require(p&&p.status==="PASS"&&r.process!==null&&r.context_after!==null&&r.error===null,"Clean observed native pass "+name);
      if(kind!=="replay")same(r.observed_axioms,printed(name,row),"Raw exact axiom observations "+name);
      else require(r.observed_axioms===null,"Kernel replay does not fabricate axiom prints");
    }else{
      require(r.error!==null&&i===attempted.length-1,"Failed actual stage must be the terminal native prefix");
    }
    const ref=attempt.completed_stage_records[i];
    require(ref.name===name&&ref.module===module&&ref.kind===kind&&ref.classification==="NEW_SOURCE"&&ref.status===r.status,"Actual attempt/stage reference "+name);
    pinned(ref.record,rawPin("stage-results/"+name+".json"),"Whole original stage reference "+name);
    stages[name]=r;
  }
  pass("Exact attempted prefix, full-interface counts, qualified source/audit prints and zero-ledger fields");
  if (attempted.length) require(observedCompilers["before-native"],"Native prefix lacks strict before-native compiler record");
  if (observedCompilers["after-native"]) require(attempted.length===6 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler without all six passing native stages");
  if(observedCompilers["before-native"]&&observedCompilers["after-native"])same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity,"Unchanged exact compiler executable epoch");
  let previousAggregate=null;
  for (const name of names) if (observedProcesses[name]) {
    const value=observedProcesses[name].aggregate_wall_seconds;
    if (previousAggregate!==null) require(cmp(value,previousAggregate)>=0,"Nonmonotone original process sequence");
    previousAggregate=value;
  }
  const haveParent=own(values,"foundation-full93-parent-validation.json");
  let parent=null,baseEpoch=null,finalEpoch=null;
  if(haveParent){
    parent=values["foundation-full93-parent-validation.json"];
    require(parent.schema==="p196-compact25-foundation-full93-parent-validation-v1"&&parent.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED","Parent25 validation");
    same(parent.native_parent,root.parent,"Exact historical base25 authority");
    same(parent.compact_carrier,compact,"Exact retained compact authority");
    require(parent.retained_objects===25&&parent.retained_context_files===60&&parent.new_source_audit_files===4&&parent.new_source_compilations===0&&parent.accepted_object_recompilations===0&&parent.accepted_object_replays===0&&parent.runtime_provider_requests===0&&parent.provider_requests_by_component===0&&parent.canonical_ledger_written===false&&parent.trace_synthesized===false,"Parent25 restoration and zero accepted native runs");
    same(parent.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine ledger identity");
    fingerprint(parent.whole_compact_record,"Whole compact",scope.preparation_limits.archive_cap_bytes);
    require(parent.whole_compact_record.bytes===compact.archive_record.bytes&&parent.whole_compact_record.sha256===compact.archive_record.sha256,"Whole compact byte identity");
    baseEpoch=parent.parent_context_epoch;
    keys(baseEpoch,Object.keys(scope.parent_context),"Exactly restored base60 paths");
    require(Object.keys(baseEpoch).length===60,"Full parent25/60");
    for(const[path,expected]of Object.entries(scope.parent_context)){fingerprint(baseEpoch[path],path);pinned(baseEpoch[path],expected,"Restored base25 bytes "+path);}
    keys(parent.parent_object_epoch,scope.parent_contract.modules,"Exactly25 restored accepted objects");
    for(const m of scope.parent_contract.modules)same(parent.parent_object_epoch[m],baseEpoch[m.replace(/\./g,"/")+".olean"],"Parent module/path epoch "+m);
    pass("Restored25/60 matches the fixed admitted byte table with a separate current filesystem epoch");
  }
  if(attempted.length){
    require(baseEpoch,"Native stage without original parent25 validation");
    const initial=stages["01-compile"].context_before;
    keys(initial,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial25/64 context");
    for(const path of Object.keys(baseEpoch))same(initial[path],baseEpoch[path],"Same restored parent epoch "+path);
    for(const row of targets){
      fingerprint(initial[row.context_source],"New source");fingerprint(initial[row.context_audit],"Full audit");
      pinned(initial[row.context_source],row.source,"Exact new source initial");pinned(initial[row.context_audit],row.audit,"Exact complete audit initial");
    }
    let epoch=initial;
    for(const name of attempted){
      const r=stages[name],sr=byStage[name];
      same(r.context_before,epoch,"Exact sequential context before "+name);
      if(r.status!=="PASS")continue;
      if(sr.kind==="compile"){
        const path=sr.row.context_object,after=r.context_after;
        require(!own(epoch,path),"New compilation cannot overwrite an accepted object");
        keys(after,[...Object.keys(epoch),path],"Only one new compiled object "+name);
        for(const p of Object.keys(epoch))same(after[p],epoch[p],"Compile preserves complete prior epoch "+p);
        fingerprint(after[path],"New object "+name);require(after[path].bytes>0,"Empty compiled object");
        epoch=after;
      }else same(r.context_after,epoch,"Same complete object/context epoch through "+name);
      if(sr.kind==="audit")same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms,"Same source/full imported audit axiom map "+sr.row.module);
    }
    finalEpoch=epoch;
    pass("Initial25/64, sequential26/65 and27/66 with immutable accepted dependencies and same-object replay/audit");
  }
  const numericTokens={};
  for (const [name,a] of Object.entries(analyses)) numericTokens[name]={
    record:pin(e.raw_file_records[name]),tokens:a.number_tokens
  };
  const common={
    schema:"p196-foundation-full93-original-data-verification-v1",
    scope:"COMPONENT_NATIVE_ORIGINALS_AGAINST_EXTERNAL_HOST_AUTHORITY",
    host_custody_or_archive_authenticated_by_this_verifier:false,
    binary_payloads_acquired_or_authenticated_by_this_verifier:false,
    execution:Object.fromEntries(execution.map(k=>[k,e[k]])),
    host_controller_record:pin(e.host_controller_record),
    host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    original_log_record:pin(e.original_job_log_record),decoder_record:pin(e.decoder_record),
    raw_file_count:Object.keys(raw).length,raw_records:Object.fromEntries(Object.entries(e.raw_file_records).map(([k,v])=>[k,pin(v)])),
    successful_output_missing_members:missingSuccess,
    attempted_native_stages:attempted,compiler_observations:Object.keys(observedCompilers),
    all_original_number_tokens:numericTokens,
    admitted_base25_history:root.parent,exact_compact25_authority:compact,prior_native_costs:prior,native_group_caps:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    checks,check_count:checks.length
  };
  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),"Explicit partial/accepted maps required");
  const targetByModule=Object.fromEntries(targets.map(r=>[r.module,r]));
  for(const m of Object.keys(attempt.present_fresh_objects)){
    require(own(targetByModule,m),"Only the two current target objects may be listed");
    fingerprint(attempt.present_fresh_objects[m],"Observed partial object "+m);
  }
  for(const[m,f]of Object.entries(attempt.accepted_fresh_modules)){
    const row=targetByModule[m];require(row,"Unexpected or previously admitted fresh-module credit");
    const ti=targets.indexOf(row),triple=["compile","replay","audit"].map((k,j)=>String(3*ti+j+1).padStart(2,"0")+"-"+k);
    require(triple.every(n=>stages[n]&&stages[n].status==="PASS"),"Observed accepted current module needs all three genuine stages");
    require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Observed module qualification");
    pinned(f.source,row.source,"Observed module exact source");
    same(f.endpoints,row.endpoints,"Observed qualified endpoint");
    same(f.full_statements,row.full_statements,"Observed literal complete target interfaces");
    same(f.object,stages[triple[2]].context_after[row.context_object],"Observed module same compiled/replayed/audited object");
    same(f.observed_axioms,stages[triple[2]].observed_axioms,"Observed module audited axiom map");
  }
  if(e.terminal_outcome==="FAILURE"){
    require(attempt.status==="FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE"||attempt.status==="FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED","Unknown actual failure-bound attempt state");
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"foundation-full93-acceptance.json"),
      raw_export_errors:attempt.raw_export_errors,no_missing_context_or_stream_reconstructed:true};
  }
  require(haveParent&&attempted.length===6&&Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful two-module native scope");
  keys(observedCompilers,["before-native","after-native"],"Both exact compiler observations");
  const a=needJSON("foundation-full93-acceptance.json");
  require(a.schema==="p196-compact25-foundation-full93-scoped-acceptance-v1"&&a.status==="FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED","Literal full93 scoped acceptance");
  sameExecution(a,"Acceptance execution");
  same(a.native_parent,root.parent,"Acceptance exact historical base25 parent");
  same(a.compact_carrier,compact,"Acceptance exact compact320");
  const expectedCounts={fresh_module_count:2,fresh_full_endpoint_count:3,fresh_explicit_arguments:93,
    fresh_primary_explicit_arguments:93,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:3,
    fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,
    retained_parent_objects:25,retained_parent_context_files:60,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,infrastructure_new_mathematical_credit:0,
    final_context_objects:27,final_context_files:66,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,v]of Object.entries(expectedCounts))require(a[k]===v,"Acceptance exact count "+k);
  require(a.whole_genuine_ledger_unchanged===true&&a.canonical_replay_key===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false&&a.historical_full_custody_relocated_or_relabelled===false,"Acceptance genuine ledger/custody qualification");
  same(a.parent_context_epoch,baseEpoch,"Acceptance same parent25 epoch");
  same(a.final_context_records,finalEpoch,"Acceptance same final66 epoch");
  require(Object.keys(finalEpoch).length===66&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===27,"Exact final27 objects/66 files");
  same(a.whole_compact_preserved,parent.whole_compact_record,"Whole compact same epoch");
  same(a.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger,"Acceptance whole genuine ledger");
  same(a.compiler_observations,observedCompilers,"Acceptance actual compiler originals");
  same(a.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt six original stage references");
  keys(a.fresh_modules,targets.map(r=>r.module),"Exactly two new accepted consumers");
  const newObjectRecords={};
  for(const[ti,row]of targets.entries()){
    const fresh=a.fresh_modules[row.module],auditName=String(3*ti+3).padStart(2,"0")+"-audit";
    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");
    pinned(fresh.source,row.source,"Fresh exact source");
    same(fresh.object,finalEpoch[row.context_object],"Final same compiled/replayed/audited object");
    same(fresh.endpoints,row.endpoints,"Exact fully qualified endpoint");
    same(fresh.full_statements,row.full_statements,"Literal complete full24/full25/full44 type/call/argument order");
    same(fresh.supplemental_statements,row.supplemental_statements,"No supplemental interfaces");
    require(fresh.full_audit_example_count===row.audit_examples&&fresh.primary_explicit_arguments===row.primary_explicit_arguments&&fresh.supplemental_explicit_arguments===0&&fresh.source_axiom_query_count===row.source_axiom_endpoints.length&&fresh.source_axiom_query_status===row.source_axiom_query_status,"Exact full93 primary interface and source-query counts");
    same(fresh.source_observed_axioms,stages[String(3*ti+1).padStart(2,"0")+"-compile"].observed_axioms,"Accepted exact source axiom map");
    same(fresh.observed_axioms,stages[auditName].observed_axioms,"Accepted exact audited axiom map");
    newObjectRecords[row.module]=pin(fresh.object);
  }
  between(a.aggregate_native_wall_seconds,0,availableGroupWall,"Final full93 native wall is below1200",false,true);
  require(attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0,"Successful final attempt/export");
  same(attempt.accepted_fresh_modules,a.fresh_modules,"Final attempt accepted map");
  keys(attempt.present_fresh_objects,targets.map(r=>r.module),"Exactly two observed successful objects");
  for(const row of targets)same(attempt.present_fresh_objects[row.module],a.fresh_modules[row.module].object,"Same final object in attempt");
  require(cmp(attempt.aggregate_native_wall_seconds,a.aggregate_native_wall_seconds)>=0,"Attempt follows acceptance");
  pass("Actual two-module/full24+25+44 acceptance, exact final66 and zero repeated accepted native or ledger credit");
  return {...common,checks,check_count:checks.length,status:"MATCHED_FOUNDATION_FULL93_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("foundation-full93-acceptance.json"),
    accepted_modules:targets.map(r=>r.module),new_object_records:newObjectRecords,
    full_endpoints:targets.flatMap(r=>r.endpoints),full_statements:targets.flatMap(r=>r.full_statements),
    explicit_arguments:93,native_stages:6,compiler_observation_count:2,
    parent_context_files:60,initial_context_files:64,final_context_files:66,
    parent_objects:25,final_objects:27,canonical_replay_key:null,canonical_ledger_entries_added:0,
    aggregate_native_wall_lexeme:numericLexeme(a.aggregate_native_wall_seconds)};

}
