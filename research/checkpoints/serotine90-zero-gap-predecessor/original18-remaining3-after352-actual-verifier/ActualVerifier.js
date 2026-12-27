/* SOURCE-ONLY actual-output verifier for the literal remaining3-after352 producer.
   No I/O, native process, kernel replay, provider request, synthetic receipt or artifact admission.
   The host boundary must authenticate external_expected and both original bindings first.
   Byte/number/fingerprint/process primitives are explicitly reused from frozen70a; this is
   not an extension of the unrelated N4 verifier0d9a or an asserted historical six-success checker. */
function verifyOriginal18RemainingThreeActual(input,U) {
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

  require(obj(input)&&input.schema==="p196-original18-remaining3-actual-input-v1","Wrong remaining3 actual input schema");
  pinned(input.fixed_scope.record,{bytes:441765,git_blob:"4ef858ad7e38f75c9e71d2b817b686a5e106c863",sha256:"44f3f601497ee22f05d3129607693757d5fdec326e74842c06035103e573b95b"},"fixed remaining3 scope");
  const scope=hashText(input.fixed_scope.body,input.fixed_scope.record,"literal remaining3 scope").value;
  pinned(input.fixed_supplier_manifest.record,{bytes:132994,git_blob:"246e23132c769c7be2b167f93e0d6a1d95a8d810",sha256:"8cbcb2a98f36c1a9a9925d3aaf70d6b56cebca195dabd8c8f7ffbe36554067f5"},"fixed accepted supplier manifest");
  const suppliers=hashText(input.fixed_supplier_manifest.body,input.fixed_supplier_manifest.record,"literal accepted supplier manifest").value;
  const targets=scope.targets,prior=scope.retry_history,budget=scope.retry_budget,old340=scope.accepted340,old352=scope.accepted352;
  const nativePin=r=>{const p=pin(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
  require(targets.length===3&&scope.counts.new_full_endpoints===5&&scope.counts.explicit_arguments===60&&scope.counts.native_stages===9,"Exact3/full5/60/9 scope");
  same(targets.map(x=>x.full_statements.map(y=>y.explicit_arguments)),[[0,6,18],[18],[18]],"Full0+6+18/18/18 interfaces");
  for(const row of targets){
    const selected=scope.fixed_input_files.find(x=>x.path===row.source.path);
    require(selected,"Missing source fixed input");pinned(selected.record,row.source,"Exact selected source/fixed pin");
    require(row.module!==old340.module&&!own(old352.objects,row.module)&&!scope.parent_contract.modules.includes(row.module),"Accepted source cannot be a fresh target");
  }
  pinned(targets[0].source,prior.selected_prefixage_source,"Selected diagnostic-only repair source");
  pinned(targets[0].audit,prior.unchanged_prefixage_audit,"Original full PrefixAge audit unchanged");
  pinned(input.fixed_supplier_manifest.record,scope.accepted_suppliers_manifest,"Selected supplier manifest descriptor");
  same(suppliers.merged_parent_context,scope.merged_parent_context,"Fixed accepted28 context");
  same(suppliers.merged_parent_objects,scope.merged_parent_objects,"Fixed accepted28 objects");
  require(prior.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&prior.full_five_accepted===false&&prior.execution.run_id===52084367990&&prior.execution.job_id===161048305610&&prior.execution.attempt===1,"Original352 failed-batch history");
  same(prior.execution,old352.execution,"Scoped actual352 execution");
  same(scope.original340_history.execution,old340.execution,"Older actual340 provenance retained");
  same(budget.aggregate_debit,{wall_seconds:662,cpu_seconds:605},"Whole prior352 cumulative debit once");
  same(budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800},"Recorded original aggregate caps unchanged");
  same(budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative native group ceiling1200");
  same(budget.available_before_current_costs,{wall_seconds:538,cpu_seconds:595},"Remaining group ceiling after full prior charge");
  same(scope.original340_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202},"Original329/340 history retained without recharging");
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&budget.no_reset_between_stages===true&&budget.prior329_or340_doublecounted===false&&budget.accepted_prefix_cost_refunded===false&&budget.prior_cumulative_debit_is_measurement===false&&budget.prior_current352_cpu_is_measured===true&&budget.older329_cpu_exact===null,"No cost reset, refund, double debit or invented prior measurement");
  const availableGroupWall=538,availableGroupCPU=595;
  const historical={};
  keys(input.historical_accepted340_originals,Object.keys(old340.originals),"Seven original340 authority bodies kept separate");
  for(const [name,expected] of Object.entries(old340.originals)){
    const item=input.historical_accepted340_originals[name];pinned(item.record,expected,"Historical340 "+name);
    if(name==="root"||name==="peer"){
      require(typeof item.body==="string","Missing pinned authored Historical340 "+name);
      U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes)),pin(item.record),"Historical340 "+name);
      historical[name]=JSON.parse(item.body);
    } else {
      historical[name]=hashText(item.body,item.record,"Historical340 "+name).value;
    }
  }
  require(historical.root.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"&&historical.root.full_six_accepted===false&&historical.root.remaining_five_accepted===false&&historical.root.module===old340.module&&historical.root.explicit_arguments===18,"Preserved existing Root first-module admission only");
  require(historical.peer.status==="PASS_SCOPED_ONE_MODULE_FULL18_NATIVE_ORIGINAL_REVIEW"&&historical.peer.conclusion.completed_module===old340.module&&historical.peer.conclusion.full_six_acceptance===false,"Preserved independent first-module authority only");
  same(historical.root.execution,old340.execution,"Existing Root execution");
  same(historical.peer.execution,old340.execution,"Existing peer execution");
  pinned(historical.root.object,old340.object,"Existing accepted340 exact object");
  pinned(historical.peer.conclusion.object,old340.object,"Existing peer exact object");
  same(historical.root.full_statement,old340.retained_target.full_statements[0],"Existing full18 statement");
  require(historical.attempt.status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"&&historical.attempt.last_started_stage==="04-compile","Whole340 failure stays historical failure");
  const original352={},historical352Bytes={},authority352={};
  keys(input.historical_accepted352_originals,Object.keys(old352.originals),"All52 native352 originals and both historical host bindings remain separate");
  require(Object.keys(old352.originals).length===54&&Object.keys(old352.originals).filter(n=>!n.startsWith("host-bindings/")).length===52,"Exact historical52+2 membership");
  for(const [name,expected]of Object.entries(old352.originals)){
    const item=input.historical_accepted352_originals[name];pinned(item.record,expected,"Historical352 "+name);
    require(typeof item.body==="string","Missing literal historical352 bytes "+name);
    const bytes=U.utf8Encode(item.body,U.LIMITS.logical_record_bytes);
    U.assertIdentity(U.rawIdentity(bytes),pin(expected),"Historical352 whole raw "+name);
    historical352Bytes[name]=bytes;
    if(name.endsWith(".json"))original352[name]=U.parseLosslessJSON(item.body).value;
  }
  keys(input.historical_accepted352_authority,["root","peer"],"Both final scoped352 authorities");
  for(const name of ["root","peer"]){
    const descriptor=old352.authority[name],item=input.historical_accepted352_authority[name];
    pinned(item.record,descriptor,"Historical352 "+name+" admission");
    require(typeof item.body==="string","Missing full authored352 "+name);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes)),pin(descriptor),"Full authored352 "+name);
    const value=JSON.parse(item.body);
    for(const check of descriptor.checks){let leaf=value;for(const key of check.path){require(obj(leaf)||Array.isArray(leaf),"Missing authored authority path");leaf=leaf[key];}same(leaf,check.equals,"Pinned final352 authority "+name+" "+check.path.join("."));}
    authority352[name]=nativePin(descriptor);
  }
  const oldRoot=original352["host-bindings/root.json"],oldEffective=original352["host-bindings/effective.json"];
  for(const r of [oldRoot,oldEffective]){
    for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(r[k],old352.execution[k],"Actual352 original binding "+k);
    pinned(r.controller_record,old352.controller,"Actual352 literal controller");
    pinned(r.scope_record,old352.scope,"Actual352 literal scope");
    require(r.provider_requests_by_component===0,"Historical component provider count");
  }
  keys(oldEffective,Object.keys(oldRoot),"Historical352 original binding key equality");
  for(const k of Object.keys(oldRoot))if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(oldRoot[k],oldEffective[k],"Historical352 only path materialization "+k);
  const oldAttempt=original352["attempt-result.json"],oldStage06=original352["stage-results/06-audit.json"],oldFailed=original352["stage-results/07-compile.json"],oldProcess7=original352["stages/07-compile/process-result.json"];
  require(oldAttempt.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&oldAttempt.last_started_stage==="07-compile"&&oldAttempt.completed_stage_records.length===7,"Original352 whole batch remains failure");
  same(Object.keys(oldAttempt.accepted_fresh_modules).sort(),Object.keys(old352.objects).sort(),"Exactly two historically accepted352 modules");
  require(!own(original352,"compiler-after-native.json")&&!own(original352,"original18-remaining5-acceptance.json")&&oldFailed.context_after===null&&oldFailed.process===null&&oldProcess7.returncode===1&&oldProcess7.timed_out===false,"Absent historical after compiler/full acceptance and failed after-context stay absent");
  same(oldFailed.context_before,oldStage06.context_after,"Historical full31/86 joins failed07 before");
  const full86=oldStage06.context_after,excluded=old352.excluded_uncompiled_source_audit_paths;
  require(Object.keys(full86).length===86&&Object.keys(full86).filter(p=>p.endsWith(".olean")).length===31&&excluded.length===6&&new Set(excluded).size===6&&excluded.every(p=>own(full86,p)&&!p.endsWith(".olean")),"Exact original full86 and six-text projection");
  const selected80=Object.fromEntries(Object.entries(full86).filter(([p])=>!excluded.includes(p)).map(([p,r])=>[p,nativePin(r)]));
  same(selected80,old352.restored_context,"Historical accepted-only31/80 exact byte projection");
  const retainedModules=old352.retained_targets.map(r=>r.module);
  for(const [ti,row]of old352.retained_targets.entries()){
    const ns=["compile","replay","audit"].map((k,j)=>String(3*ti+j+1).padStart(2,"0")+"-"+k);
    for(const n of ns){const stage=original352["stage-results/"+n+".json"],process=original352["stages/"+n+"/process-result.json"];require(stage.status==="PASS"&&process.status==="PASS"&&process.returncode===0&&process.timed_out===false&&stage.module===row.module,"Pinned completed352 original triple");same(stage.process,process,"Historical separate process equality");pinned(stage.context_after[row.context_object],old352.objects[row.module],"Historical exact accepted352 object");}
    const f=oldAttempt.accepted_fresh_modules[row.module];
    same(f.full_statements,row.full_statements,"Historical352 full18 statement");same(f.endpoints,row.endpoints,"Historical352 full endpoint");
    pinned(f.object,old352.objects[row.module],"Historical352 accepted object");pinned(f.source,row.source,"Historical352 accepted source");
    require(f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"No historical synthetic ledger/trace");
  }
  const historicalFifteen=original352["fifteen-audit-print-observations.json"],fifteen=old352.retained_targets[1];
  require(historicalFifteen.stage===6&&historicalFifteen.module===fifteen.module&&historicalFifteen.endpoint===fifteen.endpoints[0]&&historicalFifteen.occurrences===2&&historicalFifteen.full_endpoints===1&&historicalFifteen.original_audit_bytes_changed===false,"Only retained original352 stage06 carries the Fifteen duplicate rule");
  same(historicalFifteen.printed_lists[0],historicalFifteen.printed_lists[1],"Historical identical Fifteen reports");
  require(historicalFifteen.printed_lists.length===2&&historicalFifteen.printed_lists[0].every(v=>scope.allowed_axioms.includes(v)),"Historical permitted axioms");
  const oldCosts=oldAttempt.retry_cumulative_costs;
  for(const [field,literal]of Object.entries(prior.exact_observed_decimal_literals))require(numericLexeme(oldCosts[field])===literal,"Original352 exact decimal lexeme "+field);
  same(oldCosts.conservative_prior_debit,{wall_seconds:221,cpu_seconds:202},"Original352 prior329/340 debit retained once");
  for(const [field,debit]of [["cumulative_charged_wall_seconds",662],["cumulative_charged_cpu_seconds",605]]){const [n,d]=ratio(oldCosts[field]);require(n>=0n&&(n+d-1n)/d===BigInt(debit),"Actual352 exact upward cumulative ceiling "+field);}
  const priorValidationExpected={
    schema:"p196-original18-remaining3-actual352-prior-validation-v1",status:"SCOPED_TWO_FULL18_ACCEPTED_FAILED_STAGE07_EXCLUDED",
    execution:old352.execution,authority:authority352,originals:old352.originals,retained_modules:retainedModules,
    original_full_epoch_record:old352.originals["stage-results/06-audit.json"],original_context_files:86,selected_context_files:80,selected_objects:31,
    excluded_uncompiled_source_audit_paths:excluded,original_full86_preserved_as_raw:true,after_native_compiler_observation:null,
    failed_stage_context_after:null,failed_stage_object_installed:false,exact_observed_decimal_literals:prior.exact_observed_decimal_literals,
    current352_cpu_is_measured:true,older329_cpu_is_measured:false,cumulative_debit_is_exact_measurement:false,
    conservative_aggregate_debit:budget.aggregate_debit,accepted_prefix_native_runs:0,new_mathematical_credit:0,provider_requests:0
  };
  pass("Literal three-target scope, both admitted prefixes, whole52+2 historical352 originals and conservative662/605 retained");
  const e=input.external_expected;
  require(obj(e),"Missing externally authenticated host/current execution");
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record"])pin(e[k]);
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(e[k])&&e[k]>0,"Unbound external "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Unbound actual terminal outcome");
  for(const old of [old340.execution,old352.execution])require(e.run_id!==old.run_id&&e.job_id!==old.job_id&&e.source_commit!==old.source_commit,"Current originals cannot be either historical failed attempt");
  for(const k of ["workflow_name","job_name","os_defpath"])require(typeof e[k]==="string"&&e[k].length>0,"Unbound external "+k);
  safeAbs(e.runner_temp,"runner temp");
  require(obj(e.root_component_binding)&&obj(e.effective_component_binding),"Both genuine component-binding originals required");
  const root=hashText(e.root_component_binding.body,e.root_component_binding.record,"Original Root component binding").value;
  const binding=hashText(e.effective_component_binding.body,e.effective_component_binding.record,"Materialized component binding").value;
  const execution=["source_commit","base_commit","run_id","job_id","attempt"];
  for(const k of [...execution,"workflow_name","job_name"]){same(root[k],e[k],"Root external "+k);same(binding[k],e[k],"Materialized external "+k);}
  require(root.schema==="p196-original18-remaining3-after352-run-binding-v1"&&root.state==="ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED352_FOR_THREE_FRESH"&&root.supplier_mode==="RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_RESTORE352_BUILD_THREE_NEW"&&root.provider_requests_by_component===0,"Wrong or inactive remaining3 binding");
  require(hex40(root.root_input_review),"Missing Root input review");
  pinned(root.controller_record,{bytes:57178,git_blob:"8a297eb8dfb2d31b494dde9c86924941198cf49c",sha256:"897fa870846e007fa117bd196f195357f3468fa9f7dd81baf6b81d3fbd0ac644"},"Exact reviewed remaining3 controller");
  pinned(root.scope_record,input.fixed_scope.record,"Exact bound scope");
  same(root.parent,scope.admitted_parent,"Unchanged historical317 parent authority");
  keys(binding,Object.keys(root),"Only the original component binding fields");
  for(const k of Object.keys(root))if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(root[k],binding[k],"Only materialization paths substituted "+k);
  require(binding.input_root===e.runner_temp+"/"+scope.paths.input_directory&&binding.runtime_root===e.runner_temp+"/"+scope.paths.runtime_directory&&binding.whole_current_carrier_custody===root.whole_compact_carrier_custody,"Exact local input/runtime/compact substitutions");
  safeAbs(binding.whole_current_carrier_custody,"whole compact path");
  require(binding.whole_current_carrier_custody.startsWith(e.runner_temp+"/"),"Compact must be under owned runner storage");
  const boundFirst=root.accepted340_object;
  require(obj(boundFirst)&&boundFirst.state==="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER"&&boundFirst.current_source_commit===e.source_commit&&Number.isSafeInteger(boundFirst.carrier_artifact_id)&&boundFirst.carrier_artifact_id>0&&hex40(boundFirst.carrier_custody_review),"Separately authenticated current location of accepted340 object");
  safeAbs(boundFirst.root_directory,"accepted340 current root");
  require(boundFirst.root_directory.startsWith(e.runner_temp+"/")&&typeof boundFirst.relative_path==="string"&&!boundFirst.relative_path.startsWith("/")&&!boundFirst.relative_path.includes("\\")&&boundFirst.relative_path.split("/").every(x=>x&&x!=="."&&x!==".."),"Safe genuine accepted340 member location");
  const boundSecond=root.accepted352_objects;
  require(obj(boundSecond)&&boundSecond.state==="ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBERS"&&boundSecond.current_source_commit===e.source_commit&&Number.isSafeInteger(boundSecond.carrier_artifact_id)&&boundSecond.carrier_artifact_id>0&&hex40(boundSecond.carrier_custody_review),"Separately authenticated current location of both accepted352 objects");
  safeAbs(boundSecond.root_directory,"accepted352 current root");
  require(boundSecond.root_directory.startsWith(e.runner_temp+"/"),"Accepted352 objects must be in owned storage");
  keys(boundSecond.relative_paths,Object.keys(old352.objects),"Exactly two current accepted352 member locations");
  for(const relative of Object.values(boundSecond.relative_paths))require(typeof relative==="string"&&!relative.startsWith("/")&&!relative.includes("\\")&&relative.split("/").every(x=>x&&x!=="."&&x!==".."),"Safe exact accepted352 member location");
  const compact=root.compact_parent;
  require(obj(compact)&&compact.status==="ROOT_AUTHENTICATED_COMPACT25_CUSTODY"&&Number.isSafeInteger(compact.artifact_id)&&compact.artifact_id>0&&Number.isSafeInteger(compact.run_id)&&compact.run_id>0&&Number.isSafeInteger(compact.job_id)&&compact.job_id>0&&compact.attempt===1,"Bound local compact authority");
  for(const k of ["source_commit","base_commit","root_custody_review"])require(hex40(compact[k]),"Compact "+k);
  pin(compact.primary_binding_record);if(compact.selection_record!==null)pin(compact.selection_record);
  for(const r of[compact.archive_record,compact.primary_archive_record])require(obj(r)&&Number.isSafeInteger(r.bytes)&&r.bytes>0&&/^[0-9a-f]{64}$/.test(r.sha256),"Exact compact/archive size and SHA");
  require(Number.isSafeInteger(compact.selected_files)&&compact.selected_files>0&&compact.selected_files<scope.preparation_limits.selected_file_limit&&compact.archive_files===compact.selected_files+1&&compact.artifact_id!==root.parent.artifact_id&&compact.source_commit!==e.source_commit&&Number.isSafeInteger(compact.primary_artifact_id)&&compact.primary_artifact_id>0&&compact.primary_artifact_id!==compact.artifact_id&&compact.selection_identity_mode===scope.compact_producer.selection_identity_resolution&&compact.source_compiles_claimed===0&&compact.new_mathematical_credit===0&&compact.interoperability_success_required===false,"Compact/current/history and zero-credit boundary");
  pass("Mandatory external current authority, both original bindings and separately bound accepted340/352 object locations");

  const stageRows=[],names=["compiler-before-native"],expectedSuccess=[];
  for(let t=0;t<targets.length;t++)for(let k=0;k<3;k++){
    const number=3*t+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
    stageRows.push({number,kind,name,row:targets[t],target_index:t});names.push(name);
  }
  names.push("compiler-after-native");
  const stageNames=stageRows.map(x=>x.name),byStage=Object.fromEntries(stageRows.map(x=>[x.name,x]));
  for(const n of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===70&&new Set(expectedSuccess).size===70,"Literal exact70 native success members");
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
  require(Object.keys(raw).length<=70,"Remaining3 native raw file bound");
  if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0,"Success lacks complete70 original files: "+missingSuccess.join(","));
  pass("Exact raw membership, original whole bytes and lossless decimal/large-integer tokens");
  const needJSON=name=>{require(own(values,name),"Missing original JSON: "+name);return values[name];};
  const rawPin=name=>{require(own(raw,name),"Missing original bytes: "+name);return U.rawIdentity(raw[name]);};
  const sameExecution=(r,label)=>{for(const k of execution)same(r[k],e[k],label+" "+k);};
  const cwd=e.runner_temp+"/p196-original18-remaining3-after352/context";
  require(!boundFirst.root_directory.startsWith(cwd+"/")&&boundFirst.root_directory!==cwd,"Accepted340 supplied object root is separate from native output context");
  require(!boundSecond.root_directory.startsWith(cwd+"/")&&!cwd.startsWith(boundSecond.root_directory+"/")&&boundSecond.root_directory!==cwd,"Accepted352 supplied object root and native output context must be disjoint");
  const runtime=binding.runtime_root,lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={"compiler-before-native":[lean,"--version"],"compiler-after-native":[lean,"--version"]};
  for(const s of stageRows)commands[s.name]=s.kind==="compile"?[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]:s.kind==="replay"?[checker,"-v",s.row.module]:[lean,...flags,"--root="+cwd,s.row.context_audit];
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
  function checkPriorReceipt(r,label,required){
    if(r.prior_original352_cost_validation===null){require(!required,label+" missing prior validation");}
    else same(r.prior_original352_cost_validation,priorValidationExpected,label+" exact preserved original352 admission/cost validation");
    const c=r.retry_cumulative_costs;
    require(obj(c)&&c.schema==="p196-original18-remaining3-original352-cumulative-cost-v1",label+" actual cumulative cost schema");
    same(c.original_execution,prior.execution,label+" historical cost execution");
    same(c.prior_observed_decimal_literals,prior.exact_observed_decimal_literals,label+" actual preserved prior decimal literals");
    same(c.conservative_prior_debit,budget.aggregate_debit,label+" prior662/605 charged exactly once");
    same(c.unchanged_aggregate_caps,budget.original_aggregate_caps,label+" original1800 ceilings remain");
    require(c.prior_completed_child_cpu_seconds===prior.exact_observed_decimal_literals.current_measured_child_cpu_seconds&&c.prior_completed_child_cpu_is_measured===true&&c.older329_completed_cpu_seconds===null&&c.prior_debit_is_measurement===false,label+" measured352 CPU and conservative cumulative debit stay distinct");
    for(const k of ["current_attempt_wall_seconds","current_measured_child_cpu_seconds","cumulative_charged_wall_seconds","cumulative_charged_cpu_seconds"])between(c[k],0,1000000,label+" bounded nonnegative "+k);
    for(const [k,cur,debit] of [["cumulative_charged_wall_seconds","current_attempt_wall_seconds",662],["cumulative_charged_cpu_seconds","current_measured_child_cpu_seconds",605]]){
      const a=Number(numericLexeme(c[k])),b=Number(numericLexeme(c[cur]));
      require(Number.isFinite(a)&&Number.isFinite(b)&&a===debit+b,label+" actual Python binary64 debit arithmetic "+k);
    }
    require(cmp(c.current_attempt_wall_seconds,r.aggregate_native_wall_seconds)>=0,label+" cost observation follows aggregate receipt timestamp");
    if(required){between(c.cumulative_charged_wall_seconds,0,1200,label+" total prior/current wall cap",false,true);between(c.cumulative_charged_cpu_seconds,0,1200,label+" total prior/current CPU cap",false,true);}
    return c;
  }

  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-original18-remaining3-after352-attempt-v1","Actual remaining3 attempt schema");
  sameExecution(attempt,"Current attempt");
  checkPriorReceipt(attempt,"Current attempt",e.terminal_outcome==="SUCCESS");
  require(attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false&&attempt.partial_object_presence_is_not_acceptance===true&&Array.isArray(attempt.completed_stage_records)&&Array.isArray(attempt.raw_export_errors),"Attempt no old native/ledger and exact partial semantics");
  const attempted=stageNames.filter(n=>own(values,"stage-results/"+n+".json"));
  same(attempted,stageNames.slice(0,attempted.length),"Only the contiguous current9 native prefix");
  require(attempt.completed_stage_records.length===attempted.length,"Attempt and original stage receipt counts");
  const observedProcesses={},observedCompilers={},stages={};
  for(const name of names){
    if(own(values,"stages/"+name+"/process-result.json"))observedProcesses[name]=checkProcess(name,e.terminal_outcome==="SUCCESS");
    else if(e.terminal_outcome==="SUCCESS")require(false,"Missing success process "+name);
  }
  for(const phase of ["before-native","after-native"]){
    const name="compiler-"+phase,path=name+".json";if(!own(values,path))continue;
    const c=values[path],p=observedProcesses[name];
    require(p&&p.status==="PASS"&&c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false,"Exact compiler observation "+phase);
    same(c.command,commands[name],"Compiler original command");same(c.process,p,"Compiler embedded original process");
    require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Strict original version stdout");
    fingerprint(c.lean_identity,"Actual compiler executable");require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Exact R95 executable identity");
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
      if(kind!=="replay")same(r.observed_axioms,printed(name,row,kind),"Raw exact axiom observations "+name);
      else require(r.observed_axioms===null,"Kernel replay does not fabricate axiom prints");
    }else{
      require(r.error!==null&&i===attempted.length-1,"Failed actual stage must be the terminal native prefix");
    }
    const ref=attempt.completed_stage_records[i];
    require(ref.name===name&&ref.module===module&&ref.kind===kind&&ref.classification==="NEW_SOURCE"&&ref.status===r.status,"Actual attempt/stage reference "+name);
    pinned(ref.record,rawPin("stage-results/"+name+".json"),"Whole original stage reference "+name);
    stages[name]=r;
  }
  require(!attempted.length||observedCompilers["before-native"],"Native prefix needs exact before-native compiler");
  if(observedCompilers["after-native"])require(attempted.length===9&&Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler requires complete passing9");
  let previousAggregate=null;
  for(const name of names)if(observedProcesses[name]){
    const x=observedProcesses[name].aggregate_wall_seconds;
    if(previousAggregate!==null)require(cmp(x,previousAggregate)>=0,"Observed process aggregate clocks are monotone");
    previousAggregate=x;
  }
  pass("Only the actual nine-stage prefix, exact complete callers, strict unique current axiom prints and both compiler observations where present");
  function checkEpoch(epoch,expected,label){
    keys(epoch,Object.keys(expected),label+" exact complete paths");
    for(const [path,p]of Object.entries(expected)){fingerprint(epoch[path],label+" "+path);pinned(epoch[path],p,label+" byte identity "+path);}
  }
  function objectsFrom(epoch,objects,label){
    const paths=Object.keys(epoch).filter(p=>p.endsWith(".olean")),modules=paths.map(p=>p.slice(0,-6).replace(/\//g,"."));
    keys(objects,modules,label+" complete object membership");
    for(const m of modules)same(objects[m],epoch[m.replace(/\./g,"/")+".olean"],label+" object/path epoch "+m);
  }
  let base=null,baseEpoch=null,supplierValidation=null,mergedEpoch=null,prefixValidation=null,prefix340Epoch=null,prefix352Validation=null,parentEpoch=null,finalEpoch=null;
  if(own(values,"compact25-validation.json")){
    base=values["compact25-validation.json"];
    require(base.schema==="p196-original18-six-base-parent-validation-v1"&&base.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED","Unrenamed original25 base-validation schema");
    same(base.native_parent,root.parent,"Actual base parent authority");same(base.compact_carrier,compact,"Actual local compact authority");
    require(base.retained_objects===25&&base.retained_context_files===60&&base.new_source_audit_files===0&&base.new_source_compilations===0&&base.accepted_object_recompilations===0&&base.accepted_object_replays===0&&base.runtime_provider_requests===0&&base.provider_requests_by_component===0&&base.canonical_ledger_written===false&&base.trace_synthesized===false,"Restore-only original25/60 boundary");
    same(base.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine295 ledger unchanged");
    fingerprint(base.whole_compact_record,"Whole retained compact",scope.preparation_limits.archive_cap_bytes);
    require(base.whole_compact_record.bytes===compact.archive_record.bytes&&base.whole_compact_record.sha256===compact.archive_record.sha256,"Exact whole compact byte pin");
    baseEpoch=base.parent_context_epoch;checkEpoch(baseEpoch,scope.parent_context,"Restored25/60");
    objectsFrom(baseEpoch,base.parent_object_epoch,"Original25");
  }
  if(own(values,"accepted28-validation.json")){
    require(baseEpoch,"Supplier restore without original25");supplierValidation=values["accepted28-validation.json"];
    require(supplierValidation.schema==="p196-original18-six-accepted-supplier-merge-v1"&&supplierValidation.status==="EXACT28_ACCEPTED_OBJECTS_AND71_CONTEXT_FILES_RESTORED","Existing three supplier restore schema");
    same(supplierValidation.base_native317,root.parent,"Supplier base authority");
    same(supplierValidation.actual320_original_admission,suppliers.actual320.files.root,"Original accepted OrderedBits/FirstBitZero admission");
    same(supplierValidation.actual320_independent_review,suppliers.actual320.files.peer,"Original accepted pair peer");
    same(supplierValidation.accepted65_original_admission,suppliers.accepted65.files.root,"Original accepted65 authority");
    same(supplierValidation.accepted65_published_commit,suppliers.accepted65.published_commit,"Existing accepted65 publication");
    same(supplierValidation.base_parent_context,baseEpoch,"Supplier merge preserves exact original25 epoch");
    same(supplierValidation.base_parent_objects,base.parent_object_epoch,"Supplier merge preserves25 objects");
    mergedEpoch=supplierValidation.merged_context;checkEpoch(mergedEpoch,scope.merged_parent_context,"Restored28/71");
    objectsFrom(mergedEpoch,supplierValidation.merged_objects,"Restored28");
    require(Object.keys(mergedEpoch).length===71&&Object.keys(supplierValidation.merged_objects).length===28&&Object.keys(baseEpoch).every(p=>U.equalLosslessValues(baseEpoch[p],mergedEpoch[p])),"Only11 accepted existing files added");
    const expectedProvenance={};
    for(const r of suppliers.additional_suppliers)expectedProvenance[r.module]={authority:r.authority,object:r.object,source:r.source,audit:r.audit,original_capsule:r.capsule??null,published_commit:r.published_commit??null,canonical_replay_key:null,trace:null,current_compile:false,current_replay:false,current_audit:false,new_mathematical_credit:0};
    same(supplierValidation.supplier_provenance,expectedProvenance,"All three exact existing supplier provenance records");
    require(supplierValidation.accepted_source_compiles===0&&supplierValidation.accepted_object_replays===0&&supplierValidation.accepted_audit_reruns===0&&supplierValidation.canonical_entries_added===0&&supplierValidation.trace_synthesized===false&&supplierValidation.new_mathematical_credit===0&&supplierValidation.provider_requests===0&&supplierValidation.historical_receipt_bytes_preserved===true,"No supplier native replay or new credit");
  }
  if(own(values,"accepted29-prefix340-validation.json")){
    require(mergedEpoch,"Scoped340 restore requires exact28/71");prefixValidation=values["accepted29-prefix340-validation.json"];
    require(prefixValidation.schema==="p196-original18-remaining5-actual340-restoration-v1"&&prefixValidation.status==="EXACT29_ACCEPTED_OBJECTS_AND74_CONTEXT_FILES_RESTORED","Existing first full18 restoration schema");
    same(prefixValidation.original_execution,old340.execution,"Exact original340 accepted-first execution");
    same(prefixValidation.object,old340.object,"Restored accepted-first whole object pin");
    same(prefixValidation.root_admission,old340.originals.root,"Scoped first Root authority");
    same(prefixValidation.independent_review,old340.originals.peer,"Scoped first independent authority");
    same(prefixValidation.current_carrier,boundFirst,"Current physical object location stays separate from historical provenance");
    prefix340Epoch=prefixValidation.current_context_epoch;checkEpoch(prefix340Epoch,old340.restored_context,"Restored29/74");
    objectsFrom(prefix340Epoch,prefixValidation.current_object_epoch,"Restored29");
    require(Object.keys(prefix340Epoch).length===74&&Object.keys(prefixValidation.current_object_epoch).length===29&&Object.keys(mergedEpoch).every(p=>U.equalLosslessValues(mergedEpoch[p],prefix340Epoch[p])),"Only three accepted-first files added without relabeling old epochs");
    require(prefixValidation.historical_epoch_relabelled===false&&prefixValidation.accepted_prefix_compiles===0&&prefixValidation.accepted_prefix_replays===0&&prefixValidation.accepted_prefix_audits===0&&prefixValidation.canonical_ledger_entries_added===0&&prefixValidation.new_mathematical_credit===0&&prefixValidation.provider_requests===0,"No current accepted-first compilation/replay/audit/credit");
  }
  if(own(values,"accepted31-prefix352-validation.json")){
    require(prefix340Epoch,"Scoped352 restore requires exact29/74");
    prefix352Validation=values["accepted31-prefix352-validation.json"];
    require(prefix352Validation.schema==="p196-original18-remaining3-actual352-restoration-v1"&&prefix352Validation.status==="EXACT31_ACCEPTED_OBJECTS_AND80_CONTEXT_FILES_RESTORED","Existing two full18 restoration schema");
    same(prefix352Validation.original_execution,old352.execution,"Exact original352 accepted-two execution");
    same(prefix352Validation.authority,old352.authority,"Final Root and independent accepted352 authority descriptors");
    same(prefix352Validation.current_carrier,boundSecond,"Current physical two-object location stays separate from historical provenance");
    same(prefix352Validation.original_full86_record,old352.originals["stage-results/06-audit.json"],"Whole original31/86 epoch retained");
    same(prefix352Validation.excluded_uncompiled_source_audit_paths,old352.excluded_uncompiled_source_audit_paths,"Exact historical six-text exclusion");
    parentEpoch=prefix352Validation.current_context_epoch;checkEpoch(parentEpoch,old352.restored_context,"Restored31/80");
    objectsFrom(parentEpoch,prefix352Validation.current_object_epoch,"Restored31");
    require(Object.keys(parentEpoch).length===80&&Object.keys(prefix352Validation.current_object_epoch).length===31&&Object.keys(prefix340Epoch).every(p=>U.equalLosslessValues(prefix340Epoch[p],parentEpoch[p])),"Only six accepted source/audit/object files added after29/74");
    require(prefix352Validation.original_full86_preserved_as_raw===true&&prefix352Validation.historical_epoch_relabelled===false&&prefix352Validation.failed_stage07_object_installed===false&&prefix352Validation.accepted_prefix_compiles===0&&prefix352Validation.accepted_prefix_replays===0&&prefix352Validation.accepted_prefix_audits===0&&prefix352Validation.canonical_ledger_entries_added===0&&prefix352Validation.new_mathematical_credit===0&&prefix352Validation.provider_requests===0,"No failed historical object, historical epoch relabel or accepted-prefix native action");
  }
  if(attempted.length){
    require(parentEpoch,"Native current prefix requires genuine31/80 restoration");
    const initial=stages["01-compile"].context_before;
    const added=targets.flatMap(r=>[r.context_source,r.context_audit]);
    keys(initial,[...Object.keys(parentEpoch),...added],"Exact initial31 objects/86 context files");
    for(const p of Object.keys(parentEpoch))same(initial[p],parentEpoch[p],"Initial context retains every accepted epoch "+p);
    for(const r of targets){fingerprint(initial[r.context_source],"New source");fingerprint(initial[r.context_audit],"Full audit");pinned(initial[r.context_source],r.source,"Exact source initial");pinned(initial[r.context_audit],r.audit,"Exact audit initial");}
    let epoch=initial;
    for(const name of attempted){
      const r=stages[name],sr=byStage[name];
      same(r.context_before,epoch,"Exact sequential complete context before "+name);
      if(r.status!=="PASS")continue;
      if(sr.kind==="compile"){
        const after=r.context_after,path=sr.row.context_object;
        require(!own(epoch,path),"New compile cannot overwrite an accepted object");
        keys(after,[...Object.keys(epoch),path],"Only the current new object added "+name);
        for(const p of Object.keys(epoch))same(after[p],epoch[p],"Compile preserves previous complete epoch "+p);
        fingerprint(after[path],"New object "+name);require(after[path].bytes>0,"Compiled object must be nonempty");epoch=after;
      }else same(r.context_after,epoch,"Replay/audit unchanged full context "+name);
      if(sr.kind==="audit")same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms,"Same source/full imported audit axioms "+sr.row.module);
    }
    finalEpoch=epoch;
    pass("Actual25/60 to28/71 to29/74 to31/80 to31/86 and sequential same-object epochs, without old native actions");
  }

  const tokenSummary={};
  for(const [name,a]of Object.entries(analyses))tokenSummary[name]={record:pin(e.raw_file_records[name]),token_count:a.number_tokens.length,all_tokens_retained_in_original_input:true};
  const common={
    schema:"p196-original18-remaining3-original-data-verification-v1",
    scope:"CURRENT_COMPONENT_NATIVE_ORIGINALS_AGAINST_EXTERNAL_HOST_AUTHORITY",
    execution:Object.fromEntries(execution.map(k=>[k,e[k]])),
    host_controller_record:pin(e.host_controller_record),host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    original_log_record:pin(e.original_job_log_record),decoder_record:pin(e.decoder_record),
    host_custody_or_archive_authenticated_by_this_verifier:false,
    binary_payloads_acquired_or_authenticated_by_this_verifier:false,
    raw_file_count:Object.keys(raw).length,raw_records:Object.fromEntries(Object.entries(e.raw_file_records).map(([k,v])=>[k,pin(v)])),
    successful_output_missing_members:missingSuccess,attempted_native_stages:attempted,
    compiler_observations:Object.keys(observedCompilers),original_number_token_summary:tokenSummary,
    original_numeric_tokens_rounded_or_reserialized:false,
    historical_accepted340_originals:Object.fromEntries(Object.entries(old340.originals).map(([k,v])=>[k,pin(v)])),
    existing_first_module:old340.module,existing_first_object:old340.object,
    historical_accepted352_originals:Object.fromEntries(Object.entries(old352.originals).map(([k,v])=>[k,pin(v)])),
    historical_accepted352_authority:authority352,restored_existing352_modules:retainedModules,
    restored_existing352_objects:old352.objects,original352_whole_batch_accepted:false,
    accepted352_native_runs:0,historical_fifteen_stage06_record:old352.originals["fifteen-audit-print-observations.json"],
    original340_whole_batch_accepted:false,accepted_first_recompiled_or_replayed:false,
    prior_native_history:prior,prior_native_budget_debits:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    original329_exact_cpu_measurement:null,prior_completed_cpu_debit_is_measurement:false,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    checks,check_count:checks.length
  };
  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),"Actual partial/accepted maps must remain explicit");
  const targetByModule=Object.fromEntries(targets.map(r=>[r.module,r]));
  for(const m of Object.keys(attempt.present_fresh_objects)){
    require(own(targetByModule,m),"Only current new3 partial objects may be listed");
    fingerprint(attempt.present_fresh_objects[m],"Observed partial current object "+m);
  }
  for(const [m,f]of Object.entries(attempt.accepted_fresh_modules)){
    const row=targetByModule[m];require(row,"No old or unexpected accepted current module");
    const ti=targets.indexOf(row),ns=["compile","replay","audit"].map((k,j)=>String(3*ti+j+1).padStart(2,"0")+"-"+k);
    require(ns.every(n=>stages[n]&&stages[n].status==="PASS"),"Observed accepted current module needs its complete native triple");
    require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Observed current module qualification");
    pinned(f.source,row.source,"Accepted current exact source "+m);
    same(f.endpoints,row.endpoints,"Accepted current endpoints "+m);
    same(f.full_statements,row.full_statements,"Accepted complete original statements "+m);
    same(f.object,stages[ns[2]].context_after[row.context_object],"Accepted current same-object fingerprint "+m);
    same(f.observed_axioms,stages[ns[2]].observed_axioms,"Accepted current full audit axiom map "+m);
  }
  if(e.terminal_outcome==="FAILURE"){
    require(["FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE","THREE_REMAINING_MODULES_FIVE_FULL_ENDPOINTS60_ACCEPTED"].includes(attempt.status),"Actual failure attempt status");
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"original18-remaining3-acceptance.json"),
      raw_export_errors:attempt.raw_export_errors,prior_cost_validation:attempt.prior_original352_cost_validation,
      retry_cumulative_costs:attempt.retry_cumulative_costs,no_missing_context_or_stream_reconstructed:true};
  }
  require(baseEpoch&&mergedEpoch&&prefix340Epoch&&parentEpoch&&finalEpoch&&attempted.length===9&&Object.values(stages).every(r=>r.status==="PASS"),"Complete current9 and all four restored epochs required");
  keys(observedCompilers,["before-native","after-native"],"Both genuine exact R95 observations");
  require(prefix352Validation!==null,"Successful literal31/80 restoration evidence required");
  const a=needJSON("original18-remaining3-acceptance.json");
  require(a.schema==="p196-original18-remaining3-after352-scoped-acceptance-v1"&&a.status==="THREE_REMAINING_MODULES_FIVE_FULL_ENDPOINTS60_ACCEPTED","Exact full remaining3 acceptance schema/status");
  sameExecution(a,"Current acceptance");
  const acceptedCosts=checkPriorReceipt(a,"Current acceptance",true);
  same(a.native_base_parent,root.parent,"Acceptance native base");same(a.compact_carrier,compact,"Acceptance current compact");
  same(a.accepted_supplier_manifest,scope.accepted_suppliers_manifest,"Same three existing supplier manifest");
  pinned(a.supplier_validation_record,rawPin("accepted28-validation.json"),"Original accepted28 validation receipt");
  pinned(a.accepted340_validation_record,rawPin("accepted29-prefix340-validation.json"),"Original scoped340 validation receipt");
  pinned(a.accepted352_validation_record,rawPin("accepted31-prefix352-validation.json"),"Original scoped352 validation receipt");
  const counts={fresh_module_count:3,fresh_full_endpoint_count:5,fresh_explicit_arguments:60,
    fresh_source_compilations:3,fresh_same_object_replays:3,fresh_full_imported_audits:3,
    retained_base_parent_objects:25,retained_base_parent_context_files:60,
    additional_existing_supplier_objects:6,additional_existing_supplier_files:20,
    retained_parent_objects:31,retained_parent_context_files:80,
    retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,
    infrastructure_new_mathematical_credit:0,final_context_objects:34,final_context_files:89,
    canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const [k,v]of Object.entries(counts))require(a[k]===v,"Actual exact count "+k);
  require(a.whole_genuine_ledger_unchanged===true&&a.canonical_replay_key===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false&&a.historical_full_custody_relocated_or_relabelled===false,"Actual no synthetic ledger, trace, historical relocation or relabeling");
  same(a.base_parent_context_epoch,baseEpoch,"Complete unchanged original25/60 epoch");
  same(a.base_parent_object_epoch,base.parent_object_epoch,"Complete original25 object epoch");
  same(a.parent_context_epoch,parentEpoch,"Complete restored31/80 epoch");
  same(a.parent_object_epoch,prefix352Validation.current_object_epoch,"Complete restored31 object epoch");
  same(a.final_context_records,finalEpoch,"Complete final34/89 epoch");
  require(Object.keys(finalEpoch).length===89&&Object.keys(finalEpoch).filter(k=>k.endsWith(".olean")).length===34,"Final physical34 objects/89 files");
  same(a.whole_compact_preserved,base.whole_compact_record,"Whole local compact same epoch");
  same(a.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger,"Original genuine295 ledger pin");
  same(a.compiler_observations,observedCompilers,"Both compiler originals embedded unchanged");
  same(a.current_stage_records,attempt.completed_stage_records,"Same9 actual receipt references");
  same(a.historical_fifteen_stage06_record,old352.originals["fifteen-audit-print-observations.json"],"Historical Fifteen original record retained without current parser override");
  keys(a.fresh_modules,targets.map(r=>r.module),"Exactly three current new modules");
  same(attempt.accepted_fresh_modules,a.fresh_modules,"Final attempt accepted map");
  keys(attempt.present_fresh_objects,targets.map(r=>r.module),"Exactly three observed successful fresh objects");
  const objects={},fullStatements=[],endpoints=[],axioms={};
  for(const row of targets){
    const m=row.module,f=a.fresh_modules[m];
    same(f.object,finalEpoch[row.context_object],"Final accepted same object "+m);
    same(attempt.present_fresh_objects[m],f.object,"Attempt final current object "+m);
    objects[m]=pin(f.object);fullStatements.push(...f.full_statements);endpoints.push(...f.endpoints);axioms[m]=f.observed_axioms;
  }
  require(endpoints.length===5&&fullStatements.reduce((n,s)=>n+s.explicit_arguments,0)===60,"All five full interfaces total60 arguments");
  require(attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0,"Successful terminal attempt and complete raw export");
  require(cmp(attempt.aggregate_native_wall_seconds,a.aggregate_native_wall_seconds)>=0,"Attempt timestamp follows acceptance");
  require(cmp(attempt.retry_cumulative_costs.current_measured_child_cpu_seconds,acceptedCosts.current_measured_child_cpu_seconds)>=0,"Final observed current child CPU is monotone");
  between(a.aggregate_native_wall_seconds,0,availableGroupWall,"Actual acceptance wall plus prior662 below1200",false,true);
  pass("Three actual new modules/full5/60 and final34/89; original340/352 prefixes not rerun; exact cumulative662/605 cost debit");
  return {...common,checks,check_count:checks.length,
    status:"MATCHED_REMAINING3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("original18-remaining3-acceptance.json"),
    accepted_modules:targets.map(r=>r.module),new_object_records:objects,
    full_endpoints:endpoints,full_statements:fullStatements,observed_axioms:axioms,
    explicit_arguments:60,native_stages:9,compiler_observation_count:2,
    base_parent_objects:25,base_parent_files:60,restored_supplier_objects:28,restored_supplier_files:71,
    parent_objects:31,parent_context_files:80,initial_context_files:86,final_objects:34,final_context_files:89,
    restored_existing340_object:old340.object,accepted_prefix_native_runs:0,
    canonical_replay_key:null,canonical_ledger_entries_added:0,
    aggregate_native_wall_lexeme:numericLexeme(a.aggregate_native_wall_seconds),
    acceptance_cumulative_costs:a.retry_cumulative_costs,attempt_cumulative_costs:attempt.retry_cumulative_costs,
    current_final_measured_child_cpu_lexeme:numericLexeme(attempt.retry_cumulative_costs.current_measured_child_cpu_seconds),
    original329_exact_cpu_measurement:null
  };
}
