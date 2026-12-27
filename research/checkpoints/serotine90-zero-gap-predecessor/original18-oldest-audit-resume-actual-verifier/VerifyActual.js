/* Audit-only actual-output verifier; no I/O or native execution.
   Reuses literal byte/number/process/epoch primitives from remaining3 actual94b84.
   Historical authored Root/peer reports are byte-authenticated and parsed as authored JSON.
   Every genuine native/current original is parsed losslessly. No current fixture exists.
   The independent outer host review authenticates every external_expected field before use. */
function verifyOriginal18OldestAuditResumeActual(input,U) {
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


  const nativePin=r=>{const p=pin(r);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
  const textBytes=(item,expected,label,authored=false)=>{
    pinned(item.record,expected,label+" record");
    require(typeof item.body==="string",label+" missing whole body");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes)),pin(expected),label+" whole original bytes");
    return authored?JSON.parse(item.body):U.parseLosslessJSON(item.body).value;
  };
  const decodeBytes=(item,expected,label,maximum)=>{
    require(obj(item),label+" missing wrapper");pinned(item.record,expected,label+" record");
    const p=pin(expected);require(p.bytes<=maximum,label+" size bound");let bytes;
    if(own(item,"base64")){require(!own(item,"parts"),label+" ambiguous transport");bytes=U.decodeCanonicalBase64(item.base64);}
    else{
      require(Array.isArray(item.parts)&&item.parts.length<=1024,label+" bounded parts");
      require(p.bytes===0?item.parts.length===0:item.parts.length>0,label+" empty parts");
      bytes=new Uint8Array(p.bytes);let offset=0;
      for(const part of item.parts){require(part.offset===offset,label+" part gap");const piece=U.decodeCanonicalBase64(part.base64);pinned(U.rawIdentity(piece),part.record,label+" part bytes");require(piece.length>0&&piece.length<=32768&&offset+piece.length<=p.bytes,label+" part bounds");bytes.set(piece,offset);offset+=piece.length;}
      require(offset===p.bytes,label+" incomplete parts");
    }
    U.assertIdentity(U.rawIdentity(bytes),p,label+" whole bytes");return bytes;
  };
  require(obj(input)&&input.schema==="p196-original18-oldest-audit-resume-actual-input-v1","Wrong audit-only actual input");
  const scopePin={bytes:132418,sha256:"1e567dd472fd4f9c997776778d8a875dba2e4dd9abe1bc0003f7e9256b7add85",git_blob:"164b834247ad4e7163eb16ce0d80c6c763670dd0"};
  const controllerPin={bytes:39680,sha256:"1a227054f5dc511fd04b2adbd654d9c6ca2a656ce4a2a4da5b63e44c0bec5fe2",git_blob:"6d494e5b926c8b71a9022448b24c38aebcb952fa"};
  const rootPin={bytes:341827,sha256:"957c547263156f194f7dabd112a6e62ffa33d604f2ef004bf517f13b3b5fdb8a",git_blob:"86b414d686f7201720f2277c8a6e2da1998b8ef0"};
  const peerPin={bytes:74367,sha256:"6a2d80eb70cdcece6d845efadaba28c3061aadaef3ffc6bc2ed8e4749f07c4fc",git_blob:"7714a8420c5842cbae920e18a913a8d61069045b"};
  const scope=textBytes(input.fixed_scope,scopePin,"fixed reviewed native scope");
  const host=textBytes(input.fixed_host_spec,{bytes:98379,sha256:"7f2d3d555d9beeef67c65af375fae9ce7c3de6599863328e931a8440c8033808",git_blob:"a9e8247264858468b771513e954f2660f15f9950"},"fixed current356 outer contract");
  const row=scope.targets[0],prior=scope.original356;
  require(scope.targets.length===1&&scope.infrastructure.length===0&&row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18,"Exactly one existing full18 audit");
  require(scope.counts.source_compiles===0&&scope.counts.same_object_replays===0&&scope.counts.full_imported_audits===1&&scope.counts.native_stages===1&&scope.counts.new_object_files===0&&scope.counts.restored_objects===34&&scope.counts.restored_context_files===89,"No new compilation, replay or object");
  same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original group1200");
  same(scope.prior_native_costs,{wall_seconds:1000,cpu_seconds:894},"Exact conservative prior1000/894");
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.per_audit_wall_seconds===60,"Unchanged nominal1800 and audit60");
  require(prior.root_admission_record===null&&prior.independent_review_record===null,"Historical source template stays unbound");
  const rootAuthority=textBytes(input.historical_authority.root,rootPin,"pinned authored final Root356",true);
  const peerAuthority=textBytes(input.historical_authority.peer,peerPin,"pinned authored independent356",true);
  require(rootAuthority.schema==="p196-root179-actual356-two-module-scoped-admission-v1"&&rootAuthority.status==="ACCEPTED_ORIGINAL356_TWO_MODULE_FOUR_ENDPOINT_PREFIX"&&rootAuthority.authority_status==="ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING","Historical scope qualification");
  require(rootAuthority.accepted_module_count===2&&rootAuthority.accepted_full_endpoint_count===4&&rootAuthority.accepted_explicit_arguments===42&&rootAuthority.accepted_native_stages===6&&!own(rootAuthority.accepted_modules,row.module),"Only original two completed modules admitted");
  require(peerAuthority.status==="PASS_INDEPENDENT_COMPLETED_TWO_MODULE_PREFIX_OLDEST_NOT_ADMITTED"&&peerAuthority.oldest.compile_and_kernel_replay_passed===true&&peerAuthority.oldest.full_endpoint_admitted===false,"Independent historical Oldest qualification");
  same(rootAuthority.execution,{...prior.execution,terminal_outcome:"FAILURE"},"Root historical execution and terminal failure");same(peerAuthority.execution,{...prior.execution,terminal_outcome:"FAILURE"},"Peer historical execution and terminal failure");
  const provisional=rootAuthority.provisional_oldest;
  require(provisional.module===row.module&&provisional.status==="SOURCE_AND_OFFICIAL_SAME_OBJECT_REPLAY_PASS_FULL_AUDIT_PENDING"&&provisional.full_endpoint_admitted===false,"Exact provisional Oldest status");
  pinned(provisional.record,prior.compiled_replayed_object,"Root compiled/replayed object");
  pinned(provisional.source,row.source,"Root unchanged compiled source");
  same(provisional.full_statements,row.full_statements,"Historical complete full18 type");
  pinned(peerAuthority.oldest.object,prior.compiled_replayed_object,"Peer unchanged compiled/replayed object");
  keys(input.historical_original356,scope.original_files.map(x=>x.member),"Complete original64 membership");
  const historical={},historicalBytes={},historicalRecords={};
  for(const item of scope.original_files){
    const bytes=decodeBytes(input.historical_original356[item.member],item.record,"original356 "+item.member,16777216);
    historicalBytes[item.member]=bytes;historicalRecords[item.member]=nativePin(item.record);
    if(item.member.endsWith(".json"))historical[item.member]=U.parseLosslessJSON(U.utf8Decode(bytes)).value;
  }
  require(Object.keys(historicalBytes).length===64,"All original64 kept");
  const oldAttempt=historical["attempt-result.json"],oldCompile=historical["stage-results/07-compile.json"],oldReplay=historical["stage-results/08-replay.json"],oldFailed=historical["stage-results/09-audit.json"];
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(oldAttempt[k],prior.execution[k],"Original356 execution "+k);
  require(oldAttempt.status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&oldAttempt.last_started_stage==="09-audit"&&!own(oldAttempt.accepted_fresh_modules,row.module),"Original whole-batch failure");
  same(oldAttempt.completed_stage_records.map(x=>[x.name,x.status]),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"].map((n,i)=>[n,i<8?"PASS":"FAILED"]),"Original nine stage prefix");
  for(const ref of oldAttempt.completed_stage_records)pinned(ref.record,historicalRecords["stage-results/"+ref.name+".json"],"Original stage raw identity "+ref.name);
  for(const [name,kind,receipt] of [["07-compile","compile",oldCompile],["08-replay","replay",oldReplay]]){
    const proc=historical["stages/"+name+"/process-result.json"],start=historical["stages/"+name+"/started.json"],inputs=historical["stage-inputs/"+name+".json"];
    require(receipt.status==="PASS"&&receipt.kind===kind&&receipt.module===row.module&&receipt.classification==="NEW_SOURCE"&&receipt.error===null,"Genuine original source/replay pass");
    same(receipt.process,proc,"Original embedded/separate "+name);same(receipt.command,proc.command,"Original command "+name);same(inputs.context_before,receipt.context_before,"Original input epoch "+name);
    require(proc.status==="PASS"&&proc.returncode===0&&proc.timed_out===false&&proc.raw_streams_complete===true&&proc.warning_seen===false&&proc.cleanup_error===null&&proc.failure===null&&proc.interrupted_signal===null&&proc.stream_limit_exceeded===false&&proc.residual_group_after_leader_exit===false,"Original native process "+name);
    for(const k of Object.keys(start))if(!["schema","status"].includes(k))same(start[k],proc[k],"Original start/result "+name+" "+k);
    for(const stream of ["stdout","stderr"])pinned(proc[stream],historicalRecords["stages/"+name+"/"+stream+".bin"],"Original stream "+name+" "+stream);
    require(receipt.canonical_replay_key===null&&receipt.ledger_written===false&&receipt.trace_synthesized===false,"No original ledger "+name);
  }
  same(oldCompile.command.slice(-3),["-o",row.context_object,row.context_source],"Official original compile command");
  same(oldReplay.command.slice(-2),["-v",row.module],"Official same-object replay command");
  same(oldCompile.context_after,oldReplay.context_before,"Original compile/replay epoch");
  same(oldReplay.context_before,oldReplay.context_after,"Original same-object replay epoch");
  same(oldReplay.context_after,oldFailed.context_before,"Original failed audit before epoch only");
  const originalEpoch=oldReplay.context_after;
  const projection=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,nativePin(v)]));
  same(projection(originalEpoch),scope.original_context_projection,"Exact original34/89 byte projection");
  require(Object.keys(originalEpoch).length===89&&Object.keys(originalEpoch).filter(k=>k.endsWith(".olean")).length===34,"Original34/89 counts");
  pinned(originalEpoch[row.context_object],prior.compiled_replayed_object,"Original unchanged Oldest object");
  pinned(originalEpoch[row.context_source],row.source,"Original unchanged source");
  pinned(originalEpoch[row.context_audit],prior.failed_audit,"Original failed audit bytes");
  same(oldCompile.observed_axioms,prior.compile_observed_axioms,"Original exact standard axioms");
  same(oldCompile.command.slice(1,5),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"],"Original strict source flags");
  require(oldReplay.observed_axioms===null,"Official replay does not fabricate source axiom observations");
  const oldPrintText=U.utf8Decode(historicalBytes["stages/07-compile/stdout.bin"])+"\n"+U.utf8Decode(historicalBytes["stages/07-compile/stderr.bin"]),oldPrints=[];
  for(const m of oldPrintText.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))oldPrints.push({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
  for(const m of oldPrintText.matchAll(/'([^']+)' does not depend on any axioms/g))oldPrints.push({endpoint:m[1],axioms:[]});
  require(oldPrints.length===1&&oldPrints[0].endpoint===row.endpoints[0]&&new Set(oldPrints[0].axioms).size===oldPrints[0].axioms.length&&oldPrints[0].axioms.every(x=>scope.allowed_axioms.includes(x)),"Genuine original07 unique allowed axiom observation");
  same({[oldPrints[0].endpoint]:[...oldPrints[0].axioms].sort()},oldCompile.observed_axioms,"Genuine original07 raw source axioms");
  const originalCompiler=historical["compiler-before-native.json"],originalCompilerProcess=historical["stages/compiler-before-native/process-result.json"];
  require(originalCompiler.status==="EXACT_VERSION_PASSED"&&originalCompiler.version===scope.runtime.expected_version&&originalCompiler.phase==="before-native"&&originalCompiler.stderr_used_for_version===false&&originalCompiler.lean_identity.sha256===scope.runtime.lean_sha256,"Original R95 exact compiler");
  same(originalCompiler.process,originalCompilerProcess,"Original compiler embedded process");
  require(originalCompilerProcess.returncode===0&&originalCompilerProcess.status==="PASS"&&originalCompilerProcess.timed_out===false&&U.utf8Decode(historicalBytes["stages/compiler-before-native/stdout.bin"]).trim()===scope.runtime.expected_version,"Original strict compiler stdout");
  for(const stream of ["stdout","stderr"])pinned(originalCompilerProcess[stream],historicalRecords["stages/compiler-before-native/"+stream+".bin"],"Original compiler raw "+stream);

  require(oldFailed.status==="FAILED"&&oldFailed.kind==="audit"&&oldFailed.process===null&&oldFailed.context_after===null&&oldFailed.observed_axioms===null,"Original failed09 NULL fields");
  const oldFailedProcess=historical["stages/09-audit/process-result.json"];
  require(oldFailedProcess.returncode===1&&oldFailedProcess.timed_out===false,"Original09 rejection not timeout");
  for(const stream of ["stdout","stderr"])pinned(oldFailedProcess[stream],historicalRecords["stages/09-audit/"+stream+".bin"],"Original failed09 stream");
  require(!own(historical,"compiler-after-native.json")&&!own(historical,"original18-remaining3-acceptance.json"),"Absent original successful completion remains absent");
  const oldCosts=oldAttempt.retry_cumulative_costs;
  same(oldCosts.conservative_prior_debit,prior.previous_debit,"Whole prior352 included exactly once");
  for(const [key,text] of Object.entries(prior.observed_cost_decimal_literals))require(numericLexeme(oldCosts[key])===text,"Original356 cost decimal "+key);
  for(const [key,debit] of [["cumulative_charged_wall_seconds",1000],["cumulative_charged_cpu_seconds",894]]){const [n,d]=ratio(oldCosts[key]);require(n>=0n&&(n+d-1n)/d===BigInt(debit),"Observed cumulative upward ceiling "+key);}
  const priorValidationExpected={schema:"p196-original18-oldest-audit-original356-cost-validation-v1",status:"EXACT_OBSERVED_COSTS_CONSERVATIVE_CEILINGS1000_894",original_execution:prior.execution,original_attempt:prior.original_attempt,observed_decimal_literals:prior.observed_cost_decimal_literals,previous_debit:prior.previous_debit,conservative_prior_debit:scope.prior_native_costs,prior_cpu_is_measured:true,prior_debit_is_measurement:false,unchanged_nominal_caps:{wall_seconds:1800,cpu_seconds:1800},cumulative_group_caps:scope.native_group_caps};
  const revised={...scope.original_context_projection,[row.context_audit]:nativePin(row.audit)};
  same(revised,scope.revised_context_projection,"Only two-open audit file changes");
  pass("Pinned final historical authority, all original64, exact original07/08, failed09 and measured prior1000/894");

  const e=input.external_expected;
  require(obj(e),"Missing externally authenticated current authority");
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])pin(e[k]);
  pinned(e.host_controller_record,{bytes:51656,sha256:"dd321ed83d5f8db5c6c11f3f3509b1e8b1532a6435b05bd23550eb51ae5027b4",git_blob:"0308853b93a74551021aabdc33bf173dd85cb0d0"},"Exact outer host");
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound current "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(e[k])&&e[k]>0,"Unbound current "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Bound actual terminal outcome required");
  require(e.source_commit!==prior.execution.source_commit&&e.run_id!==prior.execution.run_id&&e.job_id!==prior.execution.job_id,"Current audit must be a distinct real execution");
  for(const k of ["workflow_name","job_name","os_defpath"])require(typeof e[k]==="string"&&e[k].length>0,"Unbound current "+k);
  require(e.workflow_name===host.workflow.name&&e.job_name===host.workflow.job_key,"Exact reviewed workflow/current component job");
  safeAbs(e.runner_temp,"runner temporary root");
  require(e.whole_current356_authenticated===true,"Root outer boundary has not authenticated whole current356");
  require(obj(e.root_component_binding)&&obj(e.effective_component_binding),"Both separate original bindings required");
  const root=hashText(e.root_component_binding.body,e.root_component_binding.record,"Genuine current component binding").value;
  const binding=hashText(e.effective_component_binding.body,e.effective_component_binding.record,"Genuine materialized component binding").value;
  require(e.root_component_binding.body===e.effective_component_binding.body,"Direct-root producer writes both literal binding originals from the same raw bytes");
  const execution=["source_commit","base_commit","run_id","job_id","attempt"];
  for(const k of [...execution,"workflow_name","job_name"]){same(root[k],e[k],"Root current "+k);same(binding[k],e[k],"Materialized current "+k);}
  require(root.schema==="p196-original18-oldest-audit-resume-run-binding-v1"&&root.state==="ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"&&root.supplier_mode==="RESTORE34_CURRENT356_RUN_ONLY_CORRECTED_FULL18_AUDIT","Inactive or wrong audit-only binding");
  require(root.root_input_review===e.host_source_review,"Current source review binding");
  pinned(root.controller_record,controllerPin,"Exact native controller");pinned(root.scope_record,scopePin,"Exact native scope");
  same(root.parent_execution,prior.execution,"Original356 bound execution");
  require(root.parent_artifact_id===prior.artifact_id,"Only current356 parent carrier");
  same(root.parent_archive_record,prior.archive_record,"Exact current356 archive bytes and SHA");
  require(root.parent_authority_status===rootAuthority.authority_status,"Compiled/replayed audit-pending qualification");
  pinned(root.parent_root_admission_record,rootPin,"Genuine final historical Root admission");
  pinned(root.parent_independent_review_record,peerPin,"Genuine independent historical review");
  pin(root.host_parent_validation_record);
  require(root.provider_requests_by_component===0&&root.accepted_native_reruns===0,"No native provider or accepted rerun authority");
  keys(binding,Object.keys(root),"Both bindings exact field set");
  for(const k of Object.keys(root))same(root[k],binding[k],"Direct bindings identical "+k);
  require(binding.input_root===e.runner_temp+"/"+host.paths.materialized_input_directory&&binding.runtime_root===e.runner_temp+"/"+host.paths.runtime_directory,"Exact direct materialized input/runtime paths");
  require(binding.whole_current_carrier_custody===e.runner_temp+"/"+host.paths.output_directory+"/"+host.paths.archive,"One retained current356 whole path");
  for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])safeAbs(binding[k],k);
  require(!binding.input_root.startsWith(binding.runtime_root+"/")&&!binding.runtime_root.startsWith(binding.input_root+"/")&&binding.input_root!==binding.runtime_root,"Input/runtime roots disjoint");
  require(!binding.whole_current_carrier_custody.startsWith(binding.input_root+"/")&&!binding.whole_current_carrier_custody.startsWith(binding.runtime_root+"/"),"Whole carrier separate from direct roots");
  pass("Exact genuine current authority and two identical separately exported direct-root bindings");
  const names=["compiler-before-native","01-audit","compiler-after-native"],expectedSuccess=[];
  for(const name of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))expectedSuccess.push(name+".json");
    else expectedSuccess.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  expectedSuccess.push("oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===19&&new Set(expectedSuccess).size===19,"Exact nineteen-member success set");
  require(obj(input.raw_files)&&obj(e.raw_file_records),"Missing exact current native member map");
  keys(input.raw_files,Object.keys(e.raw_file_records),"Current raw map/external decoder agreement");
  const raw={},values={},analyses={};
  for(const [name,item] of Object.entries(input.raw_files)){
    require(expectedSuccess.includes(name),"Unexpected audit-only native member "+name);
    const bytes=decodeBytes(item,e.raw_file_records[name],"current "+name,name.endsWith(".bin")?16777216:8388608);
    raw[name]=bytes;
    if(name.endsWith(".json")){const parsed=U.parseLosslessJSON(U.utf8Decode(bytes));analyses[name]=parsed;values[name]=parsed.value;}
  }
  const missingSuccess=expectedSuccess.filter(n=>!own(raw,n));
  require(Object.keys(raw).length<=19,"At most nineteen native originals");
  if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0,"Success needs all nineteen original members");
  const needJSON=n=>{require(own(values,n),"Missing genuine original JSON "+n);return values[n];};
  const rawPin=n=>{require(own(raw,n),"Missing genuine original bytes "+n);return U.rawIdentity(raw[n]);};
  const sameExecution=(r,label)=>{for(const k of execution)same(r[k],e[k],label+" "+k);};
  const cwd=e.runner_temp+"/p196-original18-oldest-audit-resume/context";
  require(!binding.input_root.startsWith(cwd+"/")&&!cwd.startsWith(binding.input_root+"/")&&binding.input_root!==cwd,"Protected input separate from audit context");
  const runtime=binding.runtime_root,lean=runtime+"/"+scope.runtime.lean_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={"compiler-before-native":[lean,"--version"],"01-audit":[lean,...flags,"--root="+cwd,row.context_audit],"compiler-after-native":[lean,"--version"]};
  const availableGroupWall=200,availableGroupCPU=306;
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
    const cap=name.startsWith("compiler-")?30:name.endsWith("-audit")?60:1800;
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

  function printed(name,row,kind){
    const outBytes=raw["stages/"+name+"/stdout.bin"],errBytes=raw["stages/"+name+"/stderr.bin"];
    require(outBytes&&errBytes,"Missing original print streams");
    const text=U.utf8Decode(outBytes)+"\n"+U.utf8Decode(errBytes),found=[];
    for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))found.push({offset:m.index,endpoint:m[1],list:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
    for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g))found.push({offset:m.index,endpoint:m[1],list:[]});
    found.sort((a,b)=>a.offset-b.offset);
    const expected=kind==="compile"?row.source_axiom_endpoints:row.endpoints;
    require(found.length===expected.length&&new Set(found.map(x=>x.endpoint)).size===found.length,"Unique current axiom observations; no current Fifteen override");
    same(found.map(x=>x.endpoint).sort(),[...expected].sort(),"Exact source or complete audit endpoint set");
    const result={};
    for(const x of found){require(new Set(x.list).size===x.list.length&&x.list.every(v=>scope.allowed_axioms.includes(v)),"Disallowed or repeated axiom");result[x.endpoint]=[...x.list].sort();}
    return result;
  }
  function checkEpoch(epoch,expected,label){
    keys(epoch,Object.keys(expected),label+" exact complete paths");
    for(const [path,p]of Object.entries(expected)){fingerprint(epoch[path],label+" "+path);pinned(epoch[path],p,label+" byte identity "+path);}
  }
  function objectsFrom(epoch,objects,label){
    const paths=Object.keys(epoch).filter(p=>p.endsWith(".olean")),modules=paths.map(p=>p.slice(0,-6).replace(/\//g,"."));
    keys(objects,modules,label+" complete object membership");
    for(const m of modules)same(objects[m],epoch[m.replace(/\./g,"/")+".olean"],label+" object/path epoch "+m);
  }

  function checkCosts(receipt,label,complete){
    if(receipt.prior_original356_cost_validation===null)require(!complete,label+" missing prior validation");
    else same(receipt.prior_original356_cost_validation,priorValidationExpected,label+" exact observed prior validation");
    const c=receipt.retry_cumulative_costs;
    require(obj(c)&&c.schema==="p196-original18-oldest-audit-original356-cumulative-cost-v1",label+" cost schema");
    same(c.original_execution,prior.execution,label+" cost provenance");
    pinned(c.original_attempt,prior.original_attempt,label+" prior whole attempt");
    same(c.prior_observed_decimal_literals,prior.observed_cost_decimal_literals,label+" original measured lexemes");
    same(c.conservative_prior_debit,scope.prior_native_costs,label+" exactly one prior1000/894 charge");
    same(c.unchanged_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800},label+" nominal caps");
    same(c.cumulative_group_caps,{wall_seconds:1200,cpu_seconds:1200},label+" cumulative group caps");
    require(c.prior_debit_is_measurement===false&&c.prior_completed_child_cpu_is_measured===true,label+" measured CPU/conservative ceiling distinction");
    for(const k of ["current_attempt_wall_seconds","current_measured_child_cpu_seconds","cumulative_charged_wall_seconds","cumulative_charged_cpu_seconds"])between(c[k],0,1000000,label+" nonnegative bounded "+k);
    for(const [sum,now,debit]of [["cumulative_charged_wall_seconds","current_attempt_wall_seconds",1000],["cumulative_charged_cpu_seconds","current_measured_child_cpu_seconds",894]]){
      const a=Number(numericLexeme(c[sum])),b=Number(numericLexeme(c[now]));
      require(Number.isFinite(a)&&Number.isFinite(b)&&a===debit+b,label+" actual Python binary64 charge arithmetic "+sum);
    }
    if(complete){between(c.cumulative_charged_wall_seconds,0,1200,label+" complete wall group",false,true);between(c.cumulative_charged_cpu_seconds,0,1200,label+" complete CPU group",false,true);}
    return c;
  }
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-original18-oldest-audit-resume-attempt-v1","Exact audit-only attempt");
  sameExecution(attempt,"Current attempt");
  const costs=checkCosts(attempt,"Current attempt",e.terminal_outcome==="SUCCESS");
  require(attempt.source_compilations===0&&attempt.official_same_object_replays===0&&attempt.accepted_native_reruns===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false&&attempt.failed_stage_context_after_is_not_inferred===true&&attempt.partial_object_presence_is_not_new_acceptance===true,"No replay, compile, invented after-context or ledger");
  require(Array.isArray(attempt.completed_stage_records)&&attempt.completed_stage_records.length<=1&&Array.isArray(attempt.raw_export_errors)&&obj(attempt.completed_modules),"Attempt structured disposition");
  require(Object.keys(attempt.completed_modules).every(m=>m===row.module),"Only Oldest completion may be reported");
  const hasAudit=own(values,"stage-results/01-audit.json");
  require(attempt.completed_stage_records.length===(hasAudit?1:0),"Attempt stage-reference/raw membership");
  const observedProcesses={},observedCompilers={};
  for(const name of names){
    if(own(values,"stages/"+name+"/process-result.json"))observedProcesses[name]=checkProcess(name,e.terminal_outcome==="SUCCESS");
    else if(e.terminal_outcome==="SUCCESS")require(false,"Missing success process "+name);
  }
  for(const phase of ["before-native","after-native"]){
    const name="compiler-"+phase,path=name+".json";if(!own(values,path))continue;
    const c=values[path],p=observedProcesses[name];
    require(p&&p.status==="PASS"&&c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false,"Exact current compiler observation "+phase);
    same(c.command,commands[name],"Compiler command");same(c.process,p,"Compiler embedded/separate process");
    require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Strict compiler stdout version");
    fingerprint(c.lean_identity,"Current compiler executable");require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Literal R95 compiler identity");
    observedCompilers[phase]=c;
  }
  let previous=null;
  for(const name of names)if(observedProcesses[name]){
    const x=observedProcesses[name].aggregate_wall_seconds;
    if(previous!==null)require(cmp(x,previous)>=0,"Observed process clocks monotone");
    previous=x;
    require(cmp(costs.current_attempt_wall_seconds,x)>=0,"Attempt cost observation follows each process clock");
  }
  let restored=null,parentValidation=null,wholeCarrier=null;
  if(own(values,"oldest-audit-resume-parent-validation.json")){
    parentValidation=values["oldest-audit-resume-parent-validation.json"];
    require(parentValidation.schema==="p196-original18-oldest-audit-resume-parent-validation-v1"&&parentValidation.status==="EXACT_ORIGINAL34_89_RESTORED_WITH_ONLY_TWO_OPEN_AUDIT_REPAIR","Exact parent restoration receipt");
    sameExecution(parentValidation,"Current parent restoration");
    same(parentValidation.original_execution,prior.execution,"Restoration historical provenance");
    pinned(parentValidation.original_stage08_record,prior.original_replay,"Restoration genuine original replay");
    same(parentValidation.original_stage08_context,originalEpoch,"Whole original stage08 fingerprint epoch retained");
    require(parentValidation.original_failed_stage09_context_after===null&&parentValidation.original_failed_stage09_process===null,"Failed09 evidence not replaced");
    same(parentValidation.original_context_projection,scope.original_context_projection,"Original34/89 source projection");
    same(parentValidation.revised_context_projection,scope.revised_context_projection,"Only corrected audit changes");
    restored=parentValidation.restored_context_records;
    checkEpoch(restored,revised,"Restored audit-only34/89");
    require(Object.keys(restored).length===89&&Object.keys(restored).filter(n=>n.endsWith(".olean")).length===34&&parentValidation.restored_objects===34&&parentValidation.restored_context_files===89,"Restored exact34/89");
    pinned(parentValidation.root_admission_record,rootPin,"Restoration final Root authority");
    pinned(parentValidation.independent_review_record,peerPin,"Restoration independent authority");
    pinned(parentValidation.host_validation_record,root.host_parent_validation_record,"Restoration authenticated outer input receipt");
    same(parentValidation.audit_replacement,{before:prior.failed_audit,after:nativePin(row.audit),public_type_changed:false,compiled_source_changed:false},"Only prescribed two-open replacement");
    same(parentValidation.prior_original356_cost_validation,priorValidationExpected,"Restoration actual prior costs");
    require(parentValidation.source_compiles===0&&parentValidation.same_object_replays===0&&parentValidation.new_object_files===0&&parentValidation.accepted_native_reruns===0&&parentValidation.provider_requests_by_component===0&&parentValidation.canonical_ledger_written===false&&parentValidation.trace_synthesized===false,"Restoration does not run accepted proof or create objects");
    wholeCarrier=parentValidation.whole_current356_record;
    fingerprint(wholeCarrier,"Whole current356 carrier",prior.archive_record.bytes);
    require(wholeCarrier.bytes===prior.archive_record.bytes&&wholeCarrier.sha256===prior.archive_record.sha256,"Exact complete parent archive fingerprint");
    same(attempt.restored_context_before_audit,restored,"Attempt restored full epoch");
  }else{
    require(e.terminal_outcome!=="SUCCESS"&&!hasAudit,"No native audit can precede complete direct restoration");
    require(attempt.restored_context_before_audit===null||obj(attempt.restored_context_before_audit),"Preserve incomplete restored context without acceptance");
  }
  let stage=null,observedAxioms=null;
  if(hasAudit){
    stage=needJSON("stage-results/01-audit.json");const si=needJSON("stage-inputs/01-audit.json"),p=observedProcesses["01-audit"];
    require(restored&&observedCompilers["before-native"],"Audit requires authenticated restoration and genuine before compiler");
    require(stage.schema==="p196-original18-native-stage-v1"&&stage.kind==="audit"&&stage.classification==="CURRENT356_AUDIT_ONLY_COMPLETION"&&stage.module===row.module&&["PASS","FAILED"].includes(stage.status),"Only the literal imported full18 audit stage");
    require(stage.canonical_replay_key===null&&stage.ledger_written===false&&stage.trace_synthesized===false&&stage.mathematical_endpoint_credit===null,"No invented ledger/replay credit");
    same(stage.command,commands["01-audit"],"Strict one audit command");
    require(si.module===row.module&&si.classification===stage.classification&&si.full_interface_count===1&&si.new_mathematical_credit===null,"One complete full18 input");
    same(si.context_before,stage.context_before,"Stage full input/before epoch");
    same(stage.context_before,restored,"Exact original-restored stage epoch");
    same(si.source,restored[row.context_source],"Unchanged compiled source fingerprint");
    pinned(si.source,row.source,"Full18 source identity");
    pinned(restored[row.context_audit],row.audit,"Corrected full18 audit identity");
    same(si.direct_dependency_objects,stage.direct_dependency_objects,"Direct dependency fingerprints");
    keys(stage.direct_dependency_objects,row.imports,"Every exact direct import");
    for(const dep of row.imports)same(stage.direct_dependency_objects[dep],restored[dep.replace(/\./g,"/")+".olean"],"Existing imported object "+dep);
    if(stage.process!==null){require(p,"Embedded process lacks genuine separate original");same(stage.process,p,"Embedded audit process");}
    if(stage.status==="PASS"){
      require(p&&p.status==="PASS"&&stage.process!==null&&stage.context_after!==null&&stage.error===null,"Genuine audit process completed");
      same(stage.context_after,restored,"No source/object/audit mutation");
      observedAxioms=printed("01-audit",row,"audit");
      same(stage.observed_axioms,observedAxioms,"Actual full18 audit raw axiom output");
      same(observedAxioms,oldCompile.observed_axioms,"New full audit exactly matches genuine original07 source axioms");
    }else require(stage.error!==null,"Failed stage needs actual failure evidence");
    const ref=attempt.completed_stage_records[0];
    require(ref.name==="01-audit"&&ref.kind==="audit"&&ref.module===row.module&&ref.classification===stage.classification&&ref.status===stage.status,"Attempt references only current audit");
    pinned(ref.record,rawPin("stage-results/01-audit.json"),"Whole original current audit receipt");
  }
  if(observedCompilers["after-native"])require(stage&&stage.status==="PASS","After-compiler only follows passed current audit");
  pass("One actual audit prefix, complete restored89 epochs, original object reuse and compiler/process/axiom joins");
  const common={schema:"p196-original18-oldest-audit-resume-actual-result-v1",execution:Object.fromEntries(execution.map(k=>[k,e[k]])),historical_original356:prior.execution,historical_final_root_admission:nativePin(rootPin),historical_independent_review:nativePin(peerPin),original_compile:nativePin(prior.original_compile),original_replay:nativePin(prior.original_replay),original_failed_audit:nativePin(prior.original_failed_audit),historical_batch_failure_preserved:true,source:nativePin(row.source),original_object:nativePin(prior.compiled_replayed_object),corrected_full18_audit:nativePin(row.audit),original_log:pin(e.original_job_log_record),decoder:pin(e.decoder_record),binding_decoder:pin(e.binding_decoder_record),host_actual_output_review:e.host_actual_output_review,original_file_records:Object.fromEntries(Object.keys(raw).map(n=>[n,rawPin(n)])),binding_original_records:{current:pin(e.root_component_binding.record),materialized:pin(e.effective_component_binding.record)},current_costs:costs,prior_native_debit:scope.prior_native_costs,group_caps:scope.native_group_caps,source_compiles:0,official_replays:0,new_object_files:0,accepted_native_reruns:0,provider_or_archive_requests_by_verifier:0,canonical_ledger_entries_added:0,object_bytes_acquired_by_verifier:false,checks,current_fixture_invented:false,p196:"UNRESOLVED"};
  const acceptancePath="oldest-audit-resume-acceptance.json";
  if(e.terminal_outcome==="FAILURE"){
    require(attempt.status==="FAILED_NO_CURRENT_AUDIT_COMPLETION"||attempt.status==="OLDEST_ONE_FULL18_AUDIT_ONLY_COMPLETION_ACCEPTED","Observed failed outer execution retains native status without promotion");
    if(attempt.status==="FAILED_NO_CURRENT_AUDIT_COMPLETION")require(attempt.failure!==null,"Native failure requires actual failure record");
    pass("Genuine partial/failed current attempt preserved without Oldest endpoint admission");
    return {...common,status:"MATCHED_PARTIAL_OR_FAILED_AUDIT_ONLY_ORIGINALS_NO_NEW_ADMISSION",native_status:attempt.status,native_failure:attempt.failure,raw_export_errors:attempt.raw_export_errors,missing_success_members:missingSuccess,observed_audit_stage:stage,observed_completion_entry:attempt.completed_modules,success_receipt_present:own(values,acceptancePath),candidate_completed_endpoint_count:0,root_full18_admission:false,check_groups:checks.length};
  }
  require(stage&&stage.status==="PASS"&&observedAxioms&&restored&&wholeCarrier,"Successful exact audit needed");
  keys(observedCompilers,["before-native","after-native"],"Both current original compiler observations");
  same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity,"Same exact compiler epoch");
  require(attempt.status==="OLDEST_ONE_FULL18_AUDIT_ONLY_COMPLETION_ACCEPTED"&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0&&missingSuccess.length===0,"Complete successful native attempt");
  keys(attempt.completed_modules,[row.module],"Only one completed Oldest module");
  const acceptance=needJSON(acceptancePath);
  require(acceptance.schema==="p196-original18-oldest-audit-resume-acceptance-v1"&&acceptance.status===attempt.status,"Exact native completion receipt");
  sameExecution(acceptance,"Current completion");
  same(acceptance.original_execution,prior.execution,"Completion historical provenance");
  same(acceptance.completed_modules,attempt.completed_modules,"Attempt/completion one endpoint");
  require(acceptance.completed_module_count===1&&acceptance.completed_full_endpoint_count===1&&acceptance.completed_explicit_arguments===18&&acceptance.current_source_compilations===0&&acceptance.current_same_object_replays===0&&acceptance.current_full_imported_audits===1,"Only one full18 audit completion");
  same(acceptance.current_stage_records,attempt.completed_stage_records,"One actual current stage record");
  same(acceptance.compiler_observations,observedCompilers,"Both genuine current compiler observations");
  same(acceptance.context_before_current_audit,restored,"Complete before-audit epoch");
  same(acceptance.final_context_records,restored,"Complete final epoch unchanged");
  require(acceptance.final_context_objects===34&&acceptance.final_context_files===89,"Final34/89");
  pinned(acceptance.original_stage08_record,prior.original_replay,"Original replay preserved");
  pinned(acceptance.original_failed_stage09_record,prior.original_failed_audit,"Original rejected audit preserved");
  require(acceptance.original_batch_failure_preserved===true,"No historical whole-batch success rewrite");
  same(acceptance.whole_current356_record,wholeCarrier,"Whole retained carrier epoch unchanged");
  for(const key of ["accepted_source_recompilations","accepted_same_object_replays","accepted_full_audit_reruns","new_object_files","canonical_ledger_entries_added","provider_requests_by_component"])require(acceptance[key]===0,"Zero forbidden operation "+key);
  require(acceptance.canonical_ledger_written===false&&acceptance.canonical_replay_key===null&&acceptance.trace_synthesized===false,"No synthetic ledger/trace");
  const acceptedCosts=checkCosts(acceptance,"Current completion",true);
  require(cmp(acceptedCosts.current_attempt_wall_seconds,costs.current_attempt_wall_seconds)<=0&&cmp(acceptedCosts.current_measured_child_cpu_seconds,costs.current_measured_child_cpu_seconds)<=0,"Attempt closes after native completion costs");
  for(const proc of Object.values(observedProcesses))require(cmp(acceptedCosts.current_attempt_wall_seconds,proc.aggregate_wall_seconds)>=0,"Completion cost follows every native process");
  const completed=acceptance.completed_modules[row.module];
  require(completed.status==="ORIGINAL356_SOURCE_REPLAY_AND_CURRENT_FULL18_AUDIT_COMPLETED","Old source/replay plus only new imported audit");
  pinned(completed.source,row.source,"Completed unchanged source");
  pinned(completed.original_object,prior.compiled_replayed_object,"Completed original object identity");
  same(completed.object,restored[row.context_object],"Same compiled/replayed object epoch");
  pinned(completed.object,prior.compiled_replayed_object,"No new object");
  pinned(completed.original_compile_record,prior.original_compile,"Completed original compile evidence");
  pinned(completed.original_replay_record,prior.original_replay,"Completed original replay evidence");
  pinned(completed.current_audit_record,rawPin("stage-results/01-audit.json"),"Completed genuine current full audit");
  same(completed.current_audit_record,attempt.completed_stage_records[0].record,"Literal current audit record fingerprint");
  pinned(completed.audit,row.audit,"Corrected audit exact bytes");
  same(completed.full_statements,row.full_statements,"Complete unchanged public full18 caller/result");
  same(completed.endpoints,row.endpoints,"Only Oldest endpoint");
  same(completed.observed_axioms,observedAxioms,"Complete standard axiom equality");
  require(completed.source_compilations_in_current_run===0&&completed.official_replays_in_current_run===0&&completed.current_full_imported_audits===1&&completed.canonical_replay_key===null&&completed.ledger_written===false&&completed.trace===null,"No accepted proof rerun or canonical fabrication");
  pass("Complete original07/08 plus current full18 audit, unchanged34/89, ordinary axioms and cumulative1000/894 charge");
  return {...common,status:"MATCHED_OLDEST_FULL18_AUDIT_ONLY_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",candidate_completed_module:row.module,candidate_completed_endpoint_count:1,full_statements:row.full_statements,observed_axioms:observedAxioms,restored_context:restored,final_context_records:acceptance.final_context_records,completed_module:completed,current_audit_receipt:rawPin("stage-results/01-audit.json"),compiler_observations:observedCompilers,current_completion_costs:acceptedCosts,root_full18_admission:false,missing_success_members:[],check_groups:checks.length};
}
