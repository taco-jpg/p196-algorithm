/* Focused original340 review. Pure JS; no I/O, source execution, native rerun,
   archive acquisition, or inferred missing receipts. This is a one-module prefix
   verdict, never a relaxation of the full six-module success contract. */
function verifyActual340SixthOnePrefix(input, U) {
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

  const fixedPins = {
  "utility": "1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",
  "decoder": "f0b23dd08e96aaad9b3dd705396340ac211bfee1",
  "scope": "7ce90f1fe9f715e2cd31546b46e1b6d1ad1eeada",
  "controller": "ed81be1e6b1a41059ffdb9cad89f7b26a0683e56",
  "host": "85f3c51ff5ee207818c04dbf5cb62d9afaa74800",
  "host_spec": "25bfa42434c0dbbeaaca9eb0cc6a76445fd223d0",
  "suppliers": "246e23132c769c7be2b167f93e0d6a1d95a8d810",
  "source": "a63f57e5fe6cc91504f798c7355f8694eda0cbcc",
  "execution_audit": "f10b110e03dd714ed923dbb10030ff052b52de32",
  "original_audit": "e543161ad034c169141ddef2c90505058eed3bd9",
  "log": "700394efbe21e1ed31552270d5bb9f90db64d5cb",
  "decoded": "77976e7a9f010f654a25155c38bf8e2c42223026",
  "raw_index": "6a41403e79a03bd8d47c1c156bfdefeded879b0e",
  "terminal_jobs": "24d8a93da77e9703df8486cd1ae0ff46f398663a",
  "reset_notice": "a03d4b2f32842c1d52f443e593c5b73d3d45c562",
  "activation": "fa10bc7470d54d42da8b9f6e35de099a861d6417"
};

  require(input && input.schema==="p196-actual340-sixth-one-scoped-original-review-input-v1","Input schema");
  keys(input.files,Object.keys(fixedPins),"Complete bounded original/source input");
  for(const [name,git] of Object.entries(fixedPins)) {
    const f=input.files[name];
    require(f && typeof f.body==="string","Complete original body "+name);
    require(pin(f.record).computed_git_blob===git,"Selected immutable input "+name);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(f.body,U.LIMITS.logical_record_bytes)),pin(f.record),name);
    pass("Whole immutable body "+name);
  }
  const F=input.files, parse=name=>U.parseLosslessJSON(F[name].body).value;
  const e=input.expected;
  const literalExecution={source_commit:"1c9bcbb02c864a56c7e89a0348f36eda18a582fc",
    base_commit:"2525a7a4debc179bd8576d50685daa1b3f79e08b",run_id:52071062033,job_id:161005779290,attempt:1};
  for(const [k,v] of Object.entries(literalExecution))same(e[k],v,"Observed actual340 "+k);
  require(e.terminal_outcome==="FAILURE" && e.log_requests_initiated===2 &&
    e.first_log_response==="LOST_UNKNOWN_EXTERNAL_COMPLETION","Honest failed terminal/acquisition history");
  require(e.runner_temp==="/home/runner/work/_temp" && e.os_defpath==="/bin:/usr/bin","Actual runner paths");
  const scope=parse("scope"),spec=parse("host_spec"),suppliers=parse("suppliers"),activation=parse("activation"),
    index=parse("raw_index"),jobs=parse("terminal_jobs"),reset=parse("reset_notice");
  require(jobs.total_count===1 && jobs.jobs.length===1,"Single actual job");
  const job=jobs.jobs[0];
  require(job.id===e.job_id && job.run_id===e.run_id && job.run_attempt===1 &&
    job.head_sha===e.source_commit && job.status==="completed" && job.conclusion==="failure","Observed job/source/outcome");
  require(job.workflow_name===e.workflow_name && job.name===e.job_name &&
    e.workflow_name===spec.workflow.name && e.job_name===spec.workflow.job_name,"Workflow and job names");
  for(const number of [3,5,6,7,8])require(job.steps.find(x=>x.number===number)?.conclusion==="success","Completed producer step "+number);
  require(job.steps.find(x=>x.number===4)?.conclusion==="failure","Native batch failed");
  require(activation.base_commit===e.base_commit && activation.workflow_name===e.workflow_name &&
    activation.job_name===e.job_name && activation.controller_git_blob===fixedPins.host &&
    activation.spec_git_blob===fixedPins.host_spec && activation.workflow_git_blob==="6b470857690ff80d51c2f8683619fe71bd89ed29" &&
    activation.root_host_review==="3ed2b4c19c2565d8228519b6fa2119eef565a7b0" &&
    activation.fresh_carrier_clearance==="2e55796057125e70194b68593b5b01f7a43048e9","Actual committed activation/source binding");
  require(index.log_requests_initiated===2 && index.first_log_response===e.first_log_response &&
    index.acquisition_notice===fixedPins.reset_notice && reset.responses_preserved_locally===false &&
    reset.prior_external_calls_may_have_completed===true && reset.prior_acquisition_attempts.six340_log===1,
    "Lost first response is retained, not represented as one unique request");
  for(const k of Object.keys(literalExecution))same(index[k],e[k],"Raw index actual execution "+k);
  pinned(index.original_log,F.log.record,"Raw index/original whole log");
  pinned(index.decoded,F.decoded.record,"Raw index/complete decoded records");
  pinned(spec.component.controller,F.controller.record,"Executed component controller");
  pinned(spec.component.spec,F.scope.record,"Executed component scope");
  pinned(scope.accepted_suppliers_manifest,F.suppliers.record,"Exact accepted supplier manifest");
  require(scope.counts.fresh_modules===6 && scope.counts.new_full_endpoints===8 &&
    scope.counts.explicit_arguments===114 && scope.counts.native_stages===18,"Unchanged complete six scope");
  pass("Committed activation, terminal job, exact source gate scope and two initiated log acquisitions");

  const decoder=Function(F.decoder.body+";return decodeOriginal18NativeRaw;")();
  const decoded=decoder(F.log.body,U,{expectedLog:pin(F.log.record)});
  same(decoded,parse("decoded"),"Independent decoding equals complete Root saved result");
  require(decoded.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS" && decoded.file_count===36 &&
    decoded.begin_records===36 && decoded.chunk_records===55 && decoded.complete_records===36 &&
    decoded.empty_members.length===5 && decoded.errors.length===0 && decoded.missing_members.length===0 &&
    decoded.incomplete_transfers.length===0,"Authentic raw36 extraction completeness");
  const nativeNames=["01-compile","02-replay","03-audit","04-compile"];
  const processNames=["compiler-before-native",...nativeNames];
  const parentNames=[
    "parentA0/p196-a0-core14-retained332-companion/selection.json",
    "parentA0/p196-a0-core14-retained332-evidence/artifact-bindings.json",
    "parentA0/p196-a0-core14-retained332-evidence/receipts/current-component-binding.json",
    "parentA0/p196-a0-core14-retained332-evidence/receipts/materialized-component-binding.json"];
  const expectedRaw=["compact25-validation.json","accepted28-validation.json","attempt-result.json","compiler-before-native.json",...parentNames];
  for(const n of processNames)for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+n+"/"+t);
  for(const n of nativeNames)expectedRaw.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  same(decoded.files.map(x=>x.member).sort(),expectedRaw.slice().sort(),"Exact completed raw36 member set");
  same(index.raw_files.map(x=>x.member).sort(),expectedRaw.slice().sort(),"Exact index/raw extraction bijection");
  require(index.raw_file_count===36 && index.full_six_acceptance===false,"Original raw index denies full six acceptance");
  const raw={},values={},analyses={},rawRecords={};
  for(const f of decoded.files) {
    require(!own(raw,f.member),"Unique original member");
    const bytes=U.decodeCanonicalBase64(f.base64),actual=U.rawIdentity(bytes);
    pinned(actual,f.record,"Whole decoded member "+f.member);
    const indexed=index.raw_files.find(x=>x.member===f.member);
    pinned(actual,indexed.record,"Saved whole original/member join "+f.member);
    require(indexed.path==="research/checkpoints/serotine90-zero-gap-predecessor/actual340/original/"+f.member,"Published raw path");
    raw[f.member]=bytes;rawRecords[f.member]=actual;
    if(f.member.endsWith(".json")){analyses[f.member]=U.parseLosslessJSON(U.utf8Decode(bytes));values[f.member]=analyses[f.member].value;}
    pass("Authentic whole raw member "+f.member);
  }
  const needJSON=n=>{require(own(values,n),"Missing original JSON "+n);return values[n];};
  const rawPin=n=>{require(own(raw,n),"Missing original bytes "+n);return rawRecords[n];};
  const text=n=>U.utf8Decode(raw[n]);
  const summaries={};
  for(const x of decoded.summaries){
    pinned(U.rawIdentity(U.utf8Encode(x.raw_utf8,U.LIMITS.logical_record_bytes)),x.record,"Literal console summary "+x.marker);
    (summaries[x.marker]||(summaries[x.marker]=[])).push(U.parseLosslessJSON(x.raw_utf8).value);
  }
  const oneSummary=n=>{require(summaries[n]?.length===1,"Exactly one "+n);return summaries[n][0];};
  const gate=oneSummary("ORIGINAL18_SIX_FUTURE_A0_SOURCE");
  same(gate,{explicit_arguments:114,full_endpoints:8,new_modules:6,provider_requests:0,selected_files:46,
    source_commit:e.source_commit,status:"EXACT_SOURCE_GATE_PASSED"},"Original source gate");
  pass("Mixed parent16KiB/native32KiB streams decoded without a fixed chunk-size assumption");

  const row=scope.targets[0],next=scope.targets[1],module=row.module;
  require(module==="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne" &&
    row.full_statements.length===1 && row.full_statements[0].explicit_arguments===18,"Only first full18 endpoint");
  pinned(row.source,F.source.record,"Exact selected a63f source");
  pinned(row.audit,F.execution_audit.record,"Exact executed audit");
  pinned(row.original_audit,F.original_audit.record,"Exact supplied full18 audit");
  require(F.execution_audit.body===F.original_audit.body+row.execution_audit_append_only_suffix &&
    U.utf8Encode(row.execution_audit_append_only_suffix).length===146,"Only literal print suffix");
  const full=row.full_statements[0];
  require(F.source.body.includes(full.public_header) &&
    F.execution_audit.body.includes(full.full_header+full.header_delimiter) &&
    F.execution_audit.body.includes(full.full_call),"Literal public statement, complete example, and full caller");
  require(full.argument_names.length===18 && full.argument_types.length===18 &&
    full.full_call.replace(/\s+/g," ").trim().endsWith(full.argument_names.join(" ")),"All18 caller arguments");
  same(row.endpoints,[full.endpoint],"One fully qualified endpoint");
  same(row.source_axiom_endpoints,row.endpoints,"Source query is declared");
  const sourcePrints=[...F.source.body.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
  const auditPrints=[...F.execution_audit.body.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
  require(F.source.body.includes("\nnamespace "+module+"\n"),"Exact source namespace");
  same(sourcePrints,row.endpoints.map(x=>x.slice(module.length+1)),"Source-local print names resolve in exact module namespace");
  same(auditPrints,row.endpoints,"Executed full audit print declaration");
  require(F.controller.body.includes('"STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"') &&
    F.controller.body.indexOf('require(observations["compile"] == observations["audit"]')<
      F.controller.body.indexOf('self.accepted[row["module"]] ='),'Per-module acceptance follows complete triple/axiom equality');
  require(F.controller.body.indexOf('self.accepted[row["module"]] =')<
    F.controller.body.indexOf('self.observed_compiler("after-native")'),'Per-module result precedes whole-batch final observation');
  pass("Unchanged full18 statement/call and literal original-plus-print execution audit");

  function epoch(actual,expected,label) {
    keys(actual,Object.keys(expected),label+" exact paths");
    for(const [name,rec]of Object.entries(actual)){fingerprint(rec,label+" "+name);pinned(rec,expected[name],label+" byte pin "+name);}
    pass(label+" complete exact byte/fingerprint map");
  }
  function objectMap(context) {
    return Object.fromEntries(Object.entries(context).filter(([p])=>p.endsWith(".olean")).map(([p,r])=>[p.slice(0,-6).replace(/\//g,"."),r]));
  }
  function preserve(before,after,label) {
    for(const [path,rec]of Object.entries(before))same(after[path],rec,label+" "+path);
    pass(label);
  }
  const base=needJSON("compact25-validation.json"),merged=needJSON("accepted28-validation.json");
  require(base.schema==="p196-original18-six-base-parent-validation-v1" &&
    base.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED" &&
    base.retained_objects===25 && base.retained_context_files===60,"Actual base25/60 restore");
  for(const k of ["new_source_audit_files","new_source_compilations","accepted_object_recompilations","accepted_object_replays",
    "runtime_provider_requests","provider_requests_by_component"])require(base[k]===0,"No base native/provider "+k);
  require(base.canonical_ledger_written===false && base.trace_synthesized===false,"Base no synthetic ledger/trace");
  same(base.native_parent,scope.admitted_parent,"Exact historical317 native authority");
  same(base.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine ledger identity");
  epoch(base.parent_context_epoch,scope.parent_context,"Base25/full60");
  same(base.parent_object_epoch,objectMap(base.parent_context_epoch),"Base25 object map");
  require(Object.keys(base.parent_object_epoch).length===25,"Base object count");
  require(merged.schema==="p196-original18-six-accepted-supplier-merge-v1" &&
    merged.status==="EXACT28_ACCEPTED_OBJECTS_AND71_CONTEXT_FILES_RESTORED","Accepted three-supplier restore");
  same(merged.base_native317,scope.admitted_parent,"Supplier base authority");
  same(merged.base_parent_context,base.parent_context_epoch,"Unchanged base60 epoch at merge");
  same(merged.base_parent_objects,base.parent_object_epoch,"Unchanged base25 objects at merge");
  epoch(merged.merged_context,scope.merged_parent_context,"Merged28/full71");
  same(merged.merged_objects,objectMap(merged.merged_context),"Merged28 object/context correspondence");
  require(Object.keys(merged.merged_objects).length===28,"Merged object count");
  preserve(base.parent_context_epoch,merged.merged_context,"All60 base files preserved through supplier merge");
  for(const k of ["accepted_audit_reruns","accepted_object_replays","accepted_source_compiles","canonical_entries_added","new_mathematical_credit","provider_requests"])
    require(merged[k]===0,"No reexecution or credit from supplier restore "+k);
  require(merged.historical_receipt_bytes_preserved===true && merged.trace_synthesized===false,"Supplier provenance retained");
  keys(merged.supplier_provenance,suppliers.additional_suppliers.map(x=>x.module),"Exactly3 admitted supplier records");
  for(const r of suppliers.additional_suppliers){
    const p=merged.supplier_provenance[r.module];
    require(p.authority===r.authority && p.current_compile===false && p.current_replay===false &&
      p.current_audit===false && p.new_mathematical_credit===0 &&
      p.canonical_replay_key===null && p.trace===null,"Supplier is restore-only "+r.module);
    for(const key of ["source","audit","object"])pinned(p[key],r[key],"Exact supplier "+key);
    pinned(merged.merged_context[r.context_object],r.object,"Same admitted object");
    pinned(merged.merged_context[r.context_source],r.source,"Same admitted source");
    pinned(merged.merged_context[r.context_audit],r.audit,"Same admitted audit");
    if(r.ilean)pinned(merged.merged_context[r.context_ilean],r.ilean,"Same original ilean");
    if(r.capsule)pinned(p.original_capsule,r.capsule,"Whole accepted original capsule identity");
    pass("Restore-only admitted supplier "+r.module);
  }
  const stages={},stageInputs={};
  for(const name of nativeNames){stages[name]=needJSON("stage-results/"+name+".json");stageInputs[name]=needJSON("stage-inputs/"+name+".json");}
  const initialExpected={...scope.merged_parent_context};
  for(const r of scope.targets){initialExpected[r.context_source]=r.source;initialExpected[r.context_audit]=r.audit;}
  const initial=stages["01-compile"].context_before;
  epoch(initial,initialExpected,"Exact initial28/83 including all12 fresh source/audit files");
  require(Object.keys(initial).length===83 && Object.keys(objectMap(initial)).length===28,"Initial28/83 counts");
  preserve(merged.merged_context,initial,"Merged71 unchanged in initial83");

  const availableGroupWall=scope.retry_budget.cumulative_native_group_caps.wall_seconds-
    scope.retry_budget.aggregate_debit.wall_seconds;
  const availableGroupCPU=scope.retry_budget.cumulative_native_group_caps.cpu_seconds-
    scope.retry_budget.aggregate_debit.cpu_seconds;
  require(availableGroupWall===1124 && availableGroupCPU===1124 &&
    scope.retry_budget.cumulative_native_group_caps.wall_seconds===1200 &&
    scope.retry_budget.cumulative_native_group_caps.cpu_seconds===1200 &&
    scope.limits.overall_wall_seconds===1800 && scope.limits.overall_cpu_seconds===1800 &&
    scope.retry_budget.no_reset_between_stages===true,"Unchanged1200 group and prior76/76 within1800");
  const cwd=e.runner_temp+"/"+scope.work_directory+"/context";
  const runtime=e.runner_temp+"/"+scope.paths.runtime_directory;
  const lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={
    "compiler-before-native":[lean,"--version"],
    "01-compile":[lean,...flags,"--root="+cwd,"-o",row.context_object,row.context_source],
    "02-replay":[checker,"-v",module],
    "03-audit":[lean,...flags,"--root="+cwd,row.context_audit],
    "04-compile":[lean,...flags,"--root="+cwd,"-o",next.context_object,next.context_source]
  };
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
    const cap=name.startsWith("compiler-")?30:name==="03-audit"?60:1800;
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

  const processes={};
  for(const name of processNames){
    const p=checkProcess(name,name!=="04-compile");processes[name]=p;
    require(p.timed_out===false && p.interrupted_signal===null && p.stream_limit_exceeded===false &&
      p.raw_streams_complete===true && p.residual_group_after_leader_exit===false &&
      p.cleanup_error===null && p.failure===null && p.warning_seen===false,"Complete clean process-control result "+name);
    require(raw["stages/"+name+"/stderr.bin"].length===0,"Exact empty stderr "+name);
    require(cmp(p.elapsed_seconds,p.timeout_seconds)<0,"Actual elapsed within advertised process bound "+name);
  }
  require(summaries.ORIGINAL18_PROCESS?.length===5,"Five exact process summaries");
  for(let i=0;i<processNames.length;i++){
    const name=processNames[i],p=processes[name],q=summaries.ORIGINAL18_PROCESS[i];
    same(q,{name,status:p.status,returncode:p.returncode,stdout:p.stdout,stderr:p.stderr},"Console/raw process join "+name);
    if(i)require(cmp(p.aggregate_wall_seconds,processes[processNames[i-1]].aggregate_wall_seconds)>=0,"Monotone elapsed sequence");
  }
  const compiler=needJSON("compiler-before-native.json");
  require(compiler.schema==="p196-original18-exact-compiler-observation-v1" &&
    compiler.status==="EXACT_VERSION_PASSED" && compiler.phase==="before-native" &&
    compiler.stderr_used_for_version===false && compiler.version===scope.runtime.expected_version,
    "Exact original before-native compiler observation");
  same(compiler.command,commands["compiler-before-native"],"Compiler command");
  same(compiler.process,processes["compiler-before-native"],"Compiler process/raw equality");
  fingerprint(compiler.lean_identity,"Compiler executable");
  require(compiler.lean_identity.sha256===scope.runtime.lean_sha256 &&
    text("stages/compiler-before-native/stdout.bin").trim()===scope.runtime.expected_version,"Strict R95 executable and stdout version");
  require(scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9" &&
    scope.runtime.regular_file_count===4672 && scope.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "Fixed exact R95 runtime contract");
  pass("One genuine before-native compiler observation; after-native observation absent");
  function printed(name) {
    const out={},body=text("stages/"+name+"/stdout.bin");
    for(const m of body.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){
      require(!own(out,m[1]),"Unique observed endpoint "+name);
      out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
    }
    keys(out,row.endpoints,"Exact qualified first-module observed endpoint "+name);
    same(out[row.endpoints[0]],["Classical.choice","Quot.sound","propext"],"Exactly approved three axioms "+name);
    require(out[row.endpoints[0]].every(x=>scope.allowed_axioms.includes(x)),"Allowed axiom set");
    return out;
  }
  const axiomMap=printed("01-compile");
  same(printed("03-audit"),axiomMap,"Full audit/source print equality");
  require(text("stages/02-replay/stdout.bin")==="replaying "+module+"\n","Exact same-module replay output");
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-original18-six-return-oldest-attempt-v1" &&
    attempt.status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE","Failed whole-six attempt retained");
  for(const k of Object.keys(literalExecution))same(attempt[k],e[k],"Attempt/current execution "+k);
  require(attempt.completed_stage_records.length===4 && attempt.last_started_stage==="04-compile" &&
    attempt.retained_prefix_native_runs===0 && attempt.provider_requests_by_component===0 &&
    attempt.canonical_ledger_written===false && attempt.partial_object_presence_is_not_acceptance===true &&
    attempt.raw_export_errors.length===0,"Exact attempted prefix and zero-ledger boundary");
  for(let i=0;i<nativeNames.length;i++){
    const name=nativeNames[i],r=stages[name],si=stageInputs[name],target=i<3?row:next,
      kind=["compile","replay","audit","compile"][i],p=processes[name];
    require(r.schema==="p196-original18-native-stage-v1" && r.kind===kind &&
      r.module===target.module && r.classification==="NEW_SOURCE","Stage/module identity "+name);
    require(r.canonical_replay_key===null && r.ledger_written===false &&
      r.trace_synthesized===false && r.mathematical_endpoint_credit===null,"No synthetic key/trace or per-stage endpoint credit "+name);
    require(si.module===target.module && si.classification==="NEW_SOURCE" &&
      si.full_interface_count===(kind==="audit"?target.full_statements.length:null) &&
      si.new_mathematical_credit===null,"Stage input full-interface count "+name);
    same(si.context_before,r.context_before,"Original input/before context "+name);
    same(si.source,r.context_before[target.context_source],"Original source fingerprint "+name);
    pinned(si.source,target.source,"Exact actual source bytes "+name);
    pinned(r.context_before[target.context_audit],target.audit,"Exact actual audit bytes "+name);
    same(si.direct_dependency_objects,r.direct_dependency_objects,"Original direct dependency epoch "+name);
    keys(r.direct_dependency_objects,target.imports,"Exact direct import names "+name);
    for(const mod of target.imports)
      same(r.direct_dependency_objects[mod],r.context_before[mod.replace(/\./g,"/")+".olean"],"Exact imported object fingerprint "+name+" "+mod);
    same(r.command,commands[name],"Native command "+name);
    if(i<3){
      require(r.status==="PASS" && r.error===null && r.process!==null && r.context_after!==null,"Complete passing native stage "+name);
      same(r.process,p,"Embedded/separate process equality "+name);
      if(kind==="replay")require(r.observed_axioms===null,"No replay print inference");
      else same(r.observed_axioms,axiomMap,"Raw and retained axiom observation "+name);
    }else{
      require(r.status==="FAILED" && r.process===null && r.context_after===null &&
        r.observed_axioms===null && obj(r.error) && r.error.type==="RuntimeError" &&
        r.error.message==="Native process failed; exact raw/partial streams are retained: 04-compile","Genuine throwing-stage null fields");
    }
    const ref=attempt.completed_stage_records[i];
    require(ref.name===name && ref.module===target.module && ref.kind===kind &&
      ref.classification==="NEW_SOURCE" && ref.status===r.status,"Attempt/native stage reference "+name);
    pinned(ref.record,rawPin("stage-results/"+name+".json"),"Exact stage record identity "+name);
    pass("Exact native source/object/audit/process interface "+name);
  }
  const compiled=stages["01-compile"].context_after,replayed=stages["02-replay"].context_after,
    audited=stages["03-audit"].context_after;
  require(!own(initial,row.context_object),"No first fresh object before compile");
  keys(compiled,[...Object.keys(initial),row.context_object],"Compile adds exactly one object");
  preserve(initial,compiled,"All83 initial files unchanged by first compile");
  const object=compiled[row.context_object];fingerprint(object,"Exact admitted first object");
  pinned(object,{bytes:7346752,git_blob:"a0f9489199e3d01d86f79616db1fadb7b2676c3b",
    sha256:"68d75463ff0f7643277538a78cf18d208298425b6b5e476b53a0acfabb2bda61"},"Actual first object identity");
  require(numericLexeme(object.mtime_ns)==="1798354250983205666" &&
    numericLexeme(object.ctime_ns)==="1798354251206211137","Exact large-integer object timestamps retained");
  same(stages["02-replay"].context_before,compiled,"Compile-to-replay same full84 context");
  same(replayed,compiled,"Replay preserves all84 fingerprints");
  same(stages["03-audit"].context_before,replayed,"Replay-to-audit same full84 context");
  same(audited,replayed,"Full imported audit preserves all84 fingerprints");
  same(stages["04-compile"].context_before,audited,"Exact passing triple-to-failed04 before-context");
  require(Object.keys(audited).length===84 && Object.keys(objectMap(audited)).length===29,"One-module epoch29/84");
  for(const [name,r]of Object.entries(audited))fingerprint(r,"Complete triple-end context "+name);
  pass("One compile adds one object; replay/audit retain exact29-object84-file context");
  keys(attempt.accepted_fresh_modules,[module],"Exactly one scoped accepted module");
  keys(attempt.present_fresh_objects,[module],"Exactly one present fresh object");
  const accepted=attempt.accepted_fresh_modules[module];
  require(accepted.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED" &&
    accepted.canonical_replay_key===null && accepted.ledger_written===false && accepted.trace===null,"Producer one-module scoped admission boundary");
  pinned(accepted.source,row.source,"Accepted exact source");
  same(accepted.endpoints,row.endpoints,"Accepted endpoint");
  same(accepted.full_statements,row.full_statements,"Complete full18 statement/caller retained");
  same(accepted.observed_axioms,axiomMap,"Accepted audit observations");
  same(accepted.object,object,"Accepted object unchanged from complete triple");
  same(attempt.present_fresh_objects[module],object,"Same object remains at final failed-batch attempt");
  require(!own(audited,next.context_object) && !own(attempt.present_fresh_objects,next.module) &&
    !own(attempt.accepted_fresh_modules,next.module),"No failed NextCell object admission");
  pass("Producer explicitly accepts only the first full18 module; final object fingerprint is unchanged");

  const failed=processes["04-compile"],failedText=text("stages/04-compile/stdout.bin");
  require(failed.status==="FAILED" && failed.returncode===1 && failed.timed_out===false,
    "Actual stage04 compiler failure, not wall timeout");
  require(failedText.includes("ZeroGapOriginal88SelectedNextCell.lean:200:46: error: (deterministic) timeout at "+String.fromCharCode(96)+"whnf"+String.fromCharCode(96)+", maximum number of heartbeats (200000) has been reached") &&
    failedText.includes("ZeroGapOriginal88SelectedNextCell.lean:377:14: error: unknown constant 'original88_retained_donor_next_cell_of_first_bit_zero'"),
    "Exact original NextCell compiler diagnostic");
  pinned(rawPin("stages/04-compile/stdout.bin"),{bytes:493,git_blob:"aff66f6666a598e756d4815d15cd71059077e525",
    sha256:"1ccae94a96c255073f4099a999c847abe54e37034948ec1c4f18a41a0c60a3d5"},"Actual stage04 stdout");
  same(attempt.failure,{message:"Native stage rejected: 04-compile",type:"RuntimeError"},"Actual failed attempt");
  for(const missing of ["compiler-after-native.json","original18-six-acceptance.json",
    "fifteen-audit-duplicate-observation.json","stage-results/05-replay.json",
    "stages/compiler-after-native/process-result.json"])require(!own(raw,missing),"No invented unexecuted original "+missing);
  same(oneSummary("ORIGINAL18_SIX_ATTEMPT"),{accepted_fresh_modules:[module],failure:attempt.failure,
    provider_requests_by_component:0,retained_prefix_native_runs:0,stages:4,status:attempt.status},"Original attempt summary");
  require(oneSummary("ORIGINAL18_SIX_FUTURE_A0_HOST_FAILURE").type==="RuntimeError","Genuine host failure");
  pass("Stage04 failed on genuine heartbeat/unknown-constant diagnostics; later stages and final compiler absent");

  const costs=attempt.retry_cumulative_costs,prior=attempt.prior_original329_cost_validation,
    history=scope.retry_history,budget=scope.retry_budget;
  require(prior.schema==="p196-original18-six-original329-cost-validation-v1" &&
    prior.status==="PINNED_FAILED_ORIGINAL_COSTS_CHARGED_NO_ACCEPTANCE" &&
    costs.schema==="p196-original18-six-original329-cumulative-cost-v1","Actual retry-cost schemas");
  same(prior.original_execution,history.execution,"Prior failed329 execution identity");
  same(costs.original_execution,history.execution,"Cumulative prior execution identity");
  pinned(prior.original_attempt_record,history.raw_attempt,"Pinned original329 attempt");
  pinned(prior.original_process_record,history.raw_process,"Pinned original329 failed process");
  same(prior.exact_observed_decimal_literals,history.exact_observed_decimal_literals,"All original329 decimal lexemes");
  same(costs.prior_observed_decimal_literals,history.exact_observed_decimal_literals,"Cumulative original329 decimal lexemes");
  same(prior.conservative_aggregate_debit,budget.aggregate_debit,"Conservative prior76/76");
  same(costs.conservative_prior_debit,budget.aggregate_debit,"No prior debit reset");
  require(prior.completed_prior_child_cpu_seconds===null && prior.prior_cpu_debit_is_measurement===false &&
    prior.failed_objects_installed===0 && costs.prior_completed_child_cpu_seconds===null &&
    costs.prior_debit_is_measurement===false,"Unmeasured prior CPU is not fabricated");
  same(costs.unchanged_aggregate_caps,budget.original_aggregate_caps,"Original1800 caps retained");
  require(numericLexeme(attempt.aggregate_native_wall_seconds)==="144.072941223" &&
    numericLexeme(costs.current_attempt_wall_seconds)==="144.072965109" &&
    numericLexeme(costs.current_measured_child_cpu_seconds)==="125.831761" &&
    numericLexeme(costs.cumulative_charged_wall_seconds)==="220.072965109" &&
    numericLexeme(costs.cumulative_charged_cpu_seconds)==="201.831761","Current exact elapsed/CPU decimal lexemes");
  const equalsSum=(a,b,c)=>{const x=ratio(a),y=ratio(b),z=ratio(c);
    return x[0]*y[1]*z[1]===(y[0]*z[1]+z[0]*y[1])*x[1];};
  require(equalsSum(costs.cumulative_charged_wall_seconds,costs.current_attempt_wall_seconds,76) &&
    equalsSum(costs.cumulative_charged_cpu_seconds,costs.current_measured_child_cpu_seconds,76),
    "Exact prior-inclusive cumulative arithmetic");
  between(costs.cumulative_charged_wall_seconds,0,1200,"Actual charged cumulative wall");
  between(costs.cumulative_charged_cpu_seconds,0,1200,"Actual charged cumulative CPU");
  require(cmp(attempt.aggregate_native_wall_seconds,processes["04-compile"].aggregate_wall_seconds)>=0 &&
    cmp(costs.current_attempt_wall_seconds,attempt.aggregate_native_wall_seconds)>=0,"Actual elapsed sequence through final attempt");
  pass("Original329 conservative76/76 and actual340 measured costs remain exact, distinct, and below1200");

  const selection=needJSON(parentNames[0]),primary=needJSON(parentNames[1]),
    oldRoot=needJSON(parentNames[2]),oldMaterialized=needJSON(parentNames[3]);
  pinned(rawPin(parentNames[0]),spec.parent.manifest_record,"Authentic parent336 selection");
  pinned(rawPin(parentNames[1]),spec.parent.primary_binding_record,"Authentic parent336 full binding");
  pinned(selection.primary_binding_record,rawPin(parentNames[1]),"Selection/full primary binding join");
  require(selection.status==="COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION" &&
    selection.native_acceptance_claimed_by_selector===false && selection.native_processes===0 &&
    selection.provider_requests===0 && selection.selected_existing_files===138 &&
    Object.keys(selection.files).length===138 && selection.complete_artifact_regular_files===139 &&
    primary.copied_files===496 && Object.keys(primary.files).length===496 &&
    primary.status==="COMPLETE_OUTPUT_INVENTORY" && primary.native_acceptance_claimed_by_collector===false &&
    primary.retained_compact320_verified===true && primary.original332_native_objects_installed===0,
    "Parent custody is not A0 native acceptance");
  require(selection.observed_original_outcome.host_status==="FAILED_NO_FULL_A0_CORE14_ACCEPTANCE" &&
    selection.observed_original_outcome.scoped_acceptance_status===null && primary.observed_a0_acceptance===null,
    "Parent failed outcome preserved");
  for(const k of Object.keys(literalExecution)){
    same(selection[k],spec.parent[k],"Parent336 manifest execution "+k);
    same(oldRoot[k],spec.parent[k],"Parent336 original component binding "+k);
    same(oldMaterialized[k],spec.parent[k],"Parent336 materialized component binding "+k);
  }
  require(String(primary.run_id)===String(spec.parent.run_id) && primary.source_commit===spec.parent.source_commit &&
    oldRoot.source_commit!==e.source_commit,"Old parent bindings cannot stand in for current340 originals");
  for(const k of Object.keys(oldRoot))if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))
    same(oldMaterialized[k],oldRoot[k],"Only historical materialization paths differ "+k);
  same(oldRoot.compact_parent,base.compact_carrier,"Exact retained compact320 authority reused");
  pinned(primary.retained_compact320_record,selection.compact320_record,"Parent compact320 byte identity");
  require(primary.retained_compact320_record.bytes===spec.compact_parent.artifact.bytes &&
    primary.retained_compact320_record.sha256===spec.compact_parent.artifact.sha256,"Whole retained compact bytes");
  fingerprint(base.whole_compact_record,"Actual component compact file",1610612736);
  pinned(base.whole_compact_record,primary.retained_compact320_record,"Same locally retained compact reaches native component");
  require(base.compact_carrier.artifact_id===spec.compact_parent.artifact.id &&
    base.compact_carrier.source_commit===spec.compact_parent.source_commit &&
    base.compact_carrier.source_compiles_claimed===0 && base.compact_carrier.new_mathematical_credit===0,
    "No native authority from failed A0 parent");
  pinned(merged.actual320_original_admission,suppliers.actual320.files.root,"Accepted320 authority");
  pinned(merged.actual320_independent_review,suppliers.actual320.files.peer,"Accepted320 independent authority");
  pinned(merged.accepted65_original_admission,suppliers.accepted65.files.root,"Accepted65 authority");
  require(merged.accepted65_published_commit===suppliers.accepted65.published_commit,"Published65 custody identity");
  pass("Four parent336 raw records are historical custody; only admitted compact25 and three suppliers feed native context");

  const custody=oneSummary("ORIGINAL18_SIX_FUTURE_A0_CUSTODY"),companion=oneSummary("ORIGINAL18_SIX_RETRY_COMPACT");
  require(custody.status==="COMPLETE_OUTPUT_INVENTORY" && custody.files===624 &&
    custody.custody_errors===0 && custody.unverified_files===0 && custody.fallback_upload_paths.length===0 &&
    custody.whole_future_a0_verified===true && custody.retained_compact320_verified===true &&
    custody.native_acceptance===false,"Original complete custody console qualification");
  same(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},
    "Actual producer acquisition counters");
  pinned(custody.binding_record,{bytes:176223,git_blob:"95205b6724b969edea56065615ba4886129cc58b",
    sha256:"d81a3773864b62d678a1d5b6c393f0e4bcdd048f7172c9c956a1100ef49c6d04"},"Current binding identity is console-reported only");
  require(companion.status==="COMPANION_SELECTION_COMPLETE" &&
    companion.original_host_status===attempt.status && companion.native_acceptance===false &&
    companion.native_processes===0 && companion.provider_requests===0 &&
    companion.selected_existing_files===274 && companion.regular_files_including_manifest===275 &&
    companion.selected_existing_bytes===699063693 && companion.total_bytes_including_manifest===699158446,
    "Companion selection does not change failed batch outcome");
  require(companion.primary_artifact_id===17960578203 &&
    companion.primary_archive_sha256==="d86e043d572c3f894b3a9ed2207a04a4f7e686df973545b63f90c55dce21cb51",
    "Observed primary upload identity");
  pass("Complete current custody and companion console records preserve failed whole-batch outcome");

  return {
    schema:"p196-independent-actual340-sixth-one-prefix-review-v1",
    status:"PASS_ONE_FULL18_NATIVE_PREFIX_WITH_EXPLICIT_FAILED_BATCH_QUALIFICATIONS",
    checks_passed:checks.length,checks,execution:literalExecution,terminal_outcome:"FAILURE",
    accepted_module:module,source_record:pin(row.source),execution_audit_record:pin(row.audit),
    original_full_audit_record:pin(row.original_audit),full_statement:full,
    completed_native_stages:["01-compile","02-replay","03-audit"],native_stage_records:Object.fromEntries(
      nativeNames.map(n=>[n,rawPin("stage-results/"+n+".json")])),
    scoped_full_endpoints:1,scoped_explicit_arguments:18,observed_axioms:axiomMap,
    scoped_object:object,scoped_context_after_full_audit:audited,scoped_objects_after_full_audit:objectMap(audited),
    context_epochs:{base:{objects:25,files:60},merged:{objects:28,files:71},initial:{objects:28,files:83},completed_triple:{objects:29,files:84}},
    retained_prefix_native_runs:0,canonical_replay_key:null,ledger_written:false,trace:null,
    failure:{stage:"04-compile",module:next.module,source:pin(next.source),process:rawPin("stages/04-compile/process-result.json"),
      stdout:rawPin("stages/04-compile/stdout.bin"),stderr:rawPin("stages/04-compile/stderr.bin"),
      returncode:1,wall_timeout:false,diagnostic:"Deterministic200000 heartbeat at200:46 whnf; subsequent missing endpoint at377:14.",
      outer_process:null,context_after:null,accepted_failed_object:false},
    qualifications:{
      full_six_success:false,remaining_five_acceptance:false,
      final_compiler_observation_present:false,final_compiler_observation_inferred:false,
      full_context_after_failed04_present:false,full_context_after_failed04_inferred:false,
      first_object_final_attempt_fingerprint_matches:true,
      current_root_and_materialized_binding_bodies_held:false,
      current_primary_binding_body_held:false,current_archive_or_object_bytes_fetched:false,
      fresh_carrier_restore_requires_actual_whole_carrier_binding_and_object_byte_authentication:true,
      runtime_authorship:"Reviewer authored parts of the host/output plumbing; this is a separate actual-original data review, not an authorship-independent runtime source review.",
      original_source_proof_reexecution:false
    },
    exact_costs:costs,log_acquisition:{initiated:2,first_response:"LOST_UNKNOWN_EXTERNAL_COMPLETION",reset_notice:fixedPins.reset_notice},
    raw:{whole_log:pin(F.log.record),decoded:pin(F.decoded.record),index:pin(F.raw_index.record),files:36,begin:36,chunks:55,complete:36,empty:5},
    current_custody_summary:custody,companion_summary:companion,
    operations:{provider_requests:0,archive_requests:0,native_actions:0,reference_mutations:0,old_source_suite_reruns:0}
  };
}
