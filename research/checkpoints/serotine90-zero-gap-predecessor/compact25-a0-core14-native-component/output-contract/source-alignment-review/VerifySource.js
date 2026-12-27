"use strict";
function verifyA0ActualTemplateSource(input,U){
  const checks=[];
  const need=(x,m)=>{if(!x)throw Error(m);};
  const check=(label,x)=>{need(x,label);checks.push({label,status:"PASS"});};
  const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?
    "["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
  const same=(a,b)=>canonical(a)===canonical(b);
  const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
  const record=body=>pin(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)));
  const exact=x=>same(record(x.body),pin(x.record));
  const includes=(text,parts)=>parts.every(s=>text.includes(s));
  const properties=text=>[...text.matchAll(/"([a-z_]+)"\s*:/g)].map(m=>m[1]);
  const set=x=>[...new Set(x)].sort();
  check("Source-only inspection and authorship disclosure",
    input.schema==="p196-a0-core14-actual-template-source-review-input-v1"
    && input.authorship.actual_verifier_authored_by_reviewer===true
    && input.authorship.inherited_baseline_authored_by_reviewer===true
    && input.future_execution===null && Object.values(input.actions).every(v=>v===0));
  for(const key of ["template_index","output_contract","actual_verifier","actual_input_template",
                    "prior_template_source_review","component_peer_index","utility"])
    check("Exact retained whole record: "+key,exact(input[key]));
  for(const [name,value] of Object.entries(input.producer))
    check("Exact producer source/interface: "+name,exact(value));
  check("Selected actual verifier remains unchanged",
    pin(input.actual_verifier.record).git_blob==="578d5779673f94bdb8b922d874387e157437c79c");
  check("Output contract and unbound input remain unchanged",
    pin(input.output_contract.record).git_blob==="00f17e59687bb4037da4f14e4a00b18a93247503"
    && pin(input.actual_input_template.record).git_blob==="c07afbf94a91a4b94a3c2e0454226fba463246e3");
  check("Completed component121 is retained without invocation",
    pin(input.component_peer_index.record).git_blob==="c9e53516bd232ad8fbda3ee51d54b1d158546edb"
    && input.actions.component121_reruns===0 && input.actions.author239_reruns===0);
  const v=input.actual_verifier.body,p=input.producer.controller.body,
    g=input.producer.engine.body,x=input.producer.exporter.body;
  const c=JSON.parse(input.output_contract.body),t=JSON.parse(input.actual_input_template.body),
    s=JSON.parse(input.producer.scope.body),r=s.targets[0],idx=JSON.parse(input.template_index.body);
  check("Actual verifier parses as JavaScript without invocation",
    typeof Function(v+";return verifyA0Core14Actual;")()==="function");
  check("Fixed producer/controller and scope identities",
    pin(input.producer.controller.record).git_blob==="75e29e5d682c5602c30a1350a1b6f6f58f2746bf"
    && pin(input.producer.scope.record).git_blob==="4cdd7d8206cc1c6694afe1f0a6f5851908c32c92"
    && t.fixed_scope.body===input.producer.scope.body
    && same(pin(t.fixed_scope.record),pin(input.producer.scope.record))
    && v.includes("75e29e5d682c5602c30a1350a1b6f6f58f2746bf")
    && v.includes("4cdd7d8206cc1c6694afe1f0a6f5851908c32c92"));
  check("Whole template utility has its own exact identity; only canonical final newline differs",
    exact(t.byte_utility) && t.byte_utility.body+"\n"===input.utility.body
    && pin(t.byte_utility.record).git_blob==="61094a018a439ca09337395e61977ffd1612c009"
    && pin(input.utility.record).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("No fabricated future raw records or execution authority",
    t.raw_files===null && Object.values(t.external_expected).every(z=>z===null)
    && t.unresolved_host_boundary.actual_carrier===null && t.unresolved_host_boundary.not_native_ready===true);
  check("Both literal compiler phases retained",
    includes(p,['self.observed_compiler("before-native")','self.observed_compiler("after-native")'])
    && includes(v,['"compiler-before-native"','"compiler-after-native"','["before-native","after-native"]']));
  const names=["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"];
  const members=["a0-core14-parent-validation.json"];
  for(const name of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])
      members.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))members.push(name+".json");
    else members.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  members.push("a0-core14-acceptance.json","attempt-result.json");
  check("Success set is exactly31 distinct original members",
    members.length===31 && new Set(members).size===31
    && same(c.success_raw_export.members,members) && c.success_raw_export.files===31
    && idx.exact_output.raw_success_files===31);
  check("Raw producer/exporter name correspondence",
    includes(p,['"a0-core14-parent-validation.json"','"a0-core14-acceptance.json"','"attempt-result.json"'])
    && includes(x,['"started.json", "process-result.json", "stdout.bin", "stderr.bin"',
      '"stage-inputs/" + name + ".json"','"stage-results/" + name + ".json"']));
  check("Export deduplication preserves31 rather than double-counting collect_existing",
    includes(x,['if member in self.completed:','self.completed[member] == pin','return pin'])
    && includes(p,['self.raw_exporter.collect_existing()']));
  check("Artifact-only summary and preparation records are not in success31",
    !members.includes("raw-export-summary.json")&&!members.includes("component-preparation-failure.json")
    && !members.includes("binding.root.original.json"));
  check("Raw map/external extraction-map bijection is mandatory",
    includes(v,['keys(input.raw_files,Object.keys(e.raw_file_records),"Original file map/external decoder equality")',
      'require(expectedSuccess.includes(name),','pinned(item.record,e.raw_file_records[name]',
      'require(Object.keys(raw).length<=31,',
      'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,']));
  check("Whole bytes are checked against item and external original pins",
    includes(v,['U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")',
      'const pin = r =>','r.git_blob === r.computed_git_blob']));
  check("Ordered original parts cannot gap, overlap, truncate or fabricate empties",
    includes(v,['part.offset===offset','piece.length>0 && piece.length<=32768',
      'offset+piece.length<=p.bytes','require(offset===p.bytes,',
      'p.bytes===0 ? item.parts.length===0 : item.parts.length>0',
      'require(!own(item,"parts"),"Ambiguous original transport")']));
  check("Byte transport bounds agree with the producer",
    s.exporter_limits.raw_export_chunk_bytes===32768
    && s.exporter_limits.raw_export_stream_max_bytes===16777216
    && s.exporter_limits.small_input_bytes===8388608
    && v.includes('name.endsWith(".bin")?16777216:8388608')
    && v.includes("item.parts.length <= 512"));
  check("No raw JSON number is round-tripped through ordinary JSON parsing",
    includes(v,['U.parseLosslessJSON(body)','U.parseLosslessJSON(U.utf8Decode(bytes))',
      'values[name]=a.value','tokens:a.number_tokens','U.equalLosslessValues(a, b)'])
    && !v.includes("JSON.parse(") && !v.includes("JSON.stringify("));
  check("Exact rational timing comparisons preserve decimal/exponent lexemes",
    includes(v,['Number.isSafeInteger(x) && !Object.is(x, -0)',
      'typeof x[U.NUMBER_TAG] === "string"','return x.source;',
      'BigInt(m[2] + (m[3] || ""))','x[0]*y[1]-y[0]*x[1]'])
    && !v.includes("parseFloat("));
  check("Fingerprint nanoseconds retain lossless integer lexemes",
    includes(v,['"mtime_ns","ctime_ns"','numericLexeme(r[k])',
      'r.bytes === r.size','(r.mode & 0o170000) === 0o100000']));
  check("All external host/run authority fields are mandatory and NULL in template",
    same(Object.keys(t.external_expected).sort(),c.verifier_boundary.mandatory_external_expected.slice().sort())
    && includes(v,['"host_controller_record","host_run_binding_record","original_job_log_record","decoder_record"',
      '"host_source_review","host_actual_output_review","source_commit","base_commit"',
      'Number.isSafeInteger(e[k]) && e[k] > 0','e.attempt === 1']));
  check("Both complete original/effective component bindings are hash-authenticated",
    includes(v,['hashText(e.root_component_binding.body,e.root_component_binding.record',
      'hashText(e.effective_component_binding.body,e.effective_component_binding.record',
      'same(root[k],e[k]','same(binding[k],e[k]']));
  check("Effective binding permits only materialization path substitution",
    includes(v,['keys(binding,Object.keys(root)','["input_root","runtime_root","whole_current_carrier_custody"]',
      'binding.input_root === e.runner_temp+"/"+scope.paths.input_directory',
      'binding.runtime_root === e.runner_temp+"/"+scope.paths.runtime_directory',
      'binding.whole_current_carrier_custody === root.whole_compact_carrier_custody']));
  check("Scope/controller, accepted parent and compact authority remain separately bound",
    includes(v,['pinned(root.scope_record,input.fixed_scope.record',
      'same(root.parent,scope.admitted_parent',
      'ROOT_AUTHENTICATED_COMPACT25_CUSTODY',
      'compact.archive_files === compact.selected_files+1',
      'compact.artifact_id !== root.parent.artifact_id',
      'compact.source_commit !== e.source_commit']));
  const startBegin=g.indexOf('        start = {');
  const startEnd=g.indexOf('        write_json(stage / "started.json"',startBegin);
  const startFields=properties(g.slice(startBegin,startEnd));
  const resultBegin=g.indexOf('        rec = {**start');
  const resultEnd=g.indexOf('        write_json(stage / "process-result.json"',resultBegin);
  const resultFields=set([...startFields,...properties(g.slice(resultBegin,resultEnd))]);
  const consumedStart=JSON.parse(v.match(/keys\(start,(\[[^\n]+\]),"Exact process-start fields"\)/)[1]);
  const consumedExtra=JSON.parse("["+v.match(/keys\(p,\[\.\.\.Object\.keys\(start\),([^\n]+)\],"Exact process-result fields"\)/)[1]+"]");
  check("Process-start exact dictionary fields match the literal engine",same(set(startFields),set(consumedStart)));
  check("Process-result exact dictionary fields match the literal engine",
    same(resultFields,set([...consumedStart,...consumedExtra])));
  check("Process schema/start-result/source/cwd/command joins are exact",
    includes(v,['p196-original18-owned-stage-start-v1','p196-original18-owned-stage-result-v1',
      'same(p[k],start[k]','start.cwd===cwd && start.source_commit===e.source_commit',
      'same(start.command,commands[name]']));
  check("Strict R95 commands and namespace-to-module distinction match scope",
    r.module==="P196.Direct196Overflow.AZeroMinimumWidthResidueCore"
    && r.endpoints.every(ep=>ep.startsWith("Direct196Overflow.AZeroMinimumWidthResidueCore."))
    && includes(v,['"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"',
      '"01-compile":[lean,...flags,"--root="+cwd,"-o",row.context_object,row.context_source]',
      '"02-replay":[checker,"-v",module]',
      '"03-audit":[lean,...flags,"--root="+cwd,row.context_audit]']));
  check("Actual environment, one CPU/thread and memory are checked",
    includes(v,['env.LEAN_PATH===cwd','env.LEAN_SYSROOT===runtime+"/runtime/toolchain"',
      'env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath','env.LEAN_NUM_THREADS==="1"',
      'start.cpu_affinity.length===1','start.virtual_memory_bytes===8589934592']));
  check("Timeout equals min of actual remaining wall and literal stage cap",
    includes(g,['timeout = min(wall, stage_limit)','"timeout_seconds": timeout'])
    && includes(v,['const cap=name.startsWith("compiler-")?30:name==="03-audit"?60:1800',
      'cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0',
      'between(start.cpu_remaining_seconds,1,1800']));
  check("PASS requires rc0, complete streams and all original clean flags",
    includes(v,['p.status==="PASS" && p.returncode===0 && p.timed_out===false',
      'p.interrupted_signal===null','p.stream_limit_exceeded===false',
      'p.raw_streams_complete===true','p.residual_group_after_leader_exit===false',
      'p.cleanup_error===null && p.failure===null','p.warning_seen===false']));
  check("Raw stream fingerprints and warnings join actual bytes",
    includes(v,['pinned(p[k],rawPin(prefix+tail)',"declaration uses ['\"]sorry",
      'Null stream record conflicts with original']));
  check("Compiler summaries match literal schema, strict stdout and original process",
    includes(v,['p196-original18-exact-compiler-observation-v1','EXACT_VERSION_PASSED',
      'c.stderr_used_for_version===false','same(c.process,p,',
      'U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version',
      'c.lean_identity.sha256===scope.runtime.lean_sha256']));
  check("Only a contiguous native compile/replay/audit prefix is permitted",
    includes(v,['const stageNames=["01-compile","02-replay","03-audit"]',
      'same(attempted,stageNames.slice(0,attempted.length)',
      'i===attempted.length-1']));
  check("Raw attempt stage references bind every exact stage record",
    includes(v,['attempt.completed_stage_records.length===attempted.length',
      'reference.name===name && reference.module===module && reference.kind===kind',
      'reference.status===r.status','pinned(reference.record,rawPin("stage-results/"+name+".json")']));
  check("Source/audit/Foundation identities match actual same-context epochs",
    includes(v,['pinned(si.source,row.source','pinned(r.context_before[row.context_audit],row.audit',
      'same(si.source,r.context_before[row.context_source]',
      'keys(r.direct_dependency_objects,row.imports',
      'same(r.direct_dependency_objects[row.imports[0]],r.context_before[row.imports[0].replace']));
  check("Raw qualified axiom maps reject missing/extra/duplicate/disallowed endpoints",
    includes(v,['keys(out,row.endpoints','Duplicate axiom endpoint','Duplicate axiom-free endpoint',
      'scope.allowed_axioms.includes(x)','same(r.observed_axioms,printed(name)']));
  check("Exact full7+7 audit counts and whole statements are mandatory",
    same(r.full_statements.map(q=>q.explicit_arguments),[7,7])
    && includes(v,['si.full_interface_count===(kind==="audit"?2:null)',
      'same(fresh.full_statements,row.full_statements',
      'same(fresh.endpoints,row.endpoints']));
  check("Source and full imported audit observations must agree on success",
    includes(v,['same(stages["01-compile"].observed_axioms,stages["03-audit"].observed_axioms',
      'same(fresh.observed_axioms,stages["03-audit"].observed_axioms']));
  check("Parent25/60 exact byte pins and restored fingerprint epochs are preserved",
    Object.keys(s.parent_context).length===60
    && includes(v,['keys(baseEpoch,Object.keys(scope.parent_context)',
      'pinned(baseEpoch[path],expected','keys(parent.parent_object_epoch,scope.parent_contract.modules',
      'same(parent.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger']));
  check("Initial62 exact context grows only by one compiled object to63",
    includes(v,['keys(initial,[...Object.keys(baseEpoch),row.context_source,row.context_audit]',
      'keys(after,[...Object.keys(initial),row.context_object]',
      'same(after[path],initial[path]','require(after[row.context_object].bytes>0']));
  check("Replay and full audit must preserve the exact compiled63 epoch",
    includes(v,['same(stages[name].context_before,finalEpoch',
      'same(stages[name].context_after,finalEpoch',
      'same(fresh.object,finalEpoch[row.context_object]']));
  check("Both compiler observations are required for success",
    includes(v,['keys(observedCompilers,["before-native","after-native"]',
      'observedCompilers["before-native"]','observedCompilers["after-native"]']));
  check("Failed native process may retain NULL embedded process and after context",
    includes(g,['process_receipt = None','after = None','stdout, stderr, process_receipt = self.process']) &&
    includes(v,['if (r.process!==null)','if (r.status==="PASS")',
      'r.process!==null && r.context_after!==null && r.error===null']));
  check("Failure branch cannot grant component or host admission",
    includes(v,['if (e.terminal_outcome==="FAILURE")',
      'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"','full_component_admission:false',
      'no_missing_context_or_stream_reconstructed:true'])
    && v.indexOf('if (e.terminal_outcome==="FAILURE")')<v.indexOf('const a=needJSON("a0-core14-acceptance.json")'));
  check("Successful acceptance requires clean attempt and exact final maps",
    includes(v,['attempt.status===a.status && attempt.failure===null',
      'attempt.last_started_stage==="compiler-after-native" && attempt.raw_export_errors.length===0',
      'same(attempt.accepted_fresh_modules,a.fresh_modules',
      'same(attempt.present_fresh_objects[module],fresh.object',
      'same(a.current_stage_records,attempt.completed_stage_records']));
  check("Final finite wall guard and monotone process ordering retain lossless comparisons",
    includes(v,['between(a.aggregate_native_wall_seconds,0,1800',
      'cmp(value,previousAggregate)>=0',
      'cmp(attempt.aggregate_native_wall_seconds,a.aggregate_native_wall_seconds)>=0']));
  check("Canonical ledger/key/trace boundaries remain zero and null",
    includes(v,['r.canonical_replay_key===null && r.ledger_written===false && r.trace_synthesized===false',
      'a.canonical_ledger_written===false && a.trace_synthesized===false',
      'fresh.canonical_replay_key===null && fresh.ledger_written===false && fresh.trace===null']));
  check("Returned result preserves original numeric-token provenance and denies archive/binary authentication",
    includes(v,['tokens:a.number_tokens','all_original_number_tokens:numericTokens',
      'host_custody_or_archive_authenticated_by_this_verifier:false',
      'binary_payloads_acquired_or_authenticated_by_this_verifier:false',
      'full_host_or_archive_admission:false']));
  check("Future immutable host/extraction authority remains an explicit external precondition",
    c.verifier_boundary.scope.includes("externally authenticated")
    && c.verifier_boundary.missing_original_policy.includes("fail closed")
    && t.unresolved_host_boundary.not_native_ready===true);
  return {
    schema:"p196-a0-core14-actual-template-source-inspection-checks-v1",
    status:"PASS_SOURCE_INSPECTION_NO_ACTUAL_DATA_EXECUTION",
    count:checks.length,checks,open_defects:[],
    selected_actual_verifier:pin(input.actual_verifier.record),
    success_raw_files:31,compiler_observations:2,native_stages:3,full_endpoints:2,explicit_arguments:14,
    context:{parent_objects:25,parent_files:60,initial_files:62,final_objects:26,final_files:63},
    actual_verifier_invocations:0,success_fixtures:0,component121_reruns:0,author239_reruns:0,
    source_changes:0,qualification:"Focused source/data alignment inspection of a previously authored template. Actual host/decoder authority remains mandatory and unbound; no original-data or native acceptance verdict is produced."
  };
}
