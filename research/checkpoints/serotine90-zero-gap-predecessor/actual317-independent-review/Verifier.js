function verifyOriginal317Independent(input) {
  "use strict";
  const U = new Function(input.byte_utility + ";return P196RawDataBytes;")();
  const checks = [];
  function check(name, ok, detail) {
    checks.push({name, status: ok ? "PASS" : "FAIL", ...(detail === undefined ? {} : {detail})});
    if (!ok) throw new Error(name);
  }
  const eq = (a,b) => U.equalLosslessValues(a,b);
  const keys = o => Object.keys(o).sort();
  const num = x => typeof x === "number" ? x : Number(x.source);
  const bytes = s => U.utf8Encode(s, U.LIMITS.logical_record_bytes);
  const identity = s => U.rawIdentity(bytes(s));
  const pin = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob || r.computed_git_blob});
  const idEq = (a,b) => eq(pin(a),pin(b));
  const parse = s => U.parseLosslessJSON(s).value;
  const source = input.expected;
  for (const [name,raw] of Object.entries(input.originals))
    check("complete-original-identity:"+name,idEq(identity(raw),input.original_records[name]));
  const scope = JSON.parse(input.originals.scope);
  const host = JSON.parse(input.originals.host_spec);
  const prior = parse(input.originals.prior311_admission);
  const decoded = JSON.parse(input.originals.raw86);
  check("frozen-scope916",identity(input.originals.scope).computed_git_blob === "91664476534743807d20ef0f4ea3378332e1b5e3");
  check("source-control-unchanged",identity(input.originals.control).computed_git_blob === "8c8026da52d4f5eba42ff9d2978989580b1b7a5c"
        && identity(input.originals.engine).computed_git_blob === "c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  check("raw-decoder-claims-qualified",decoded.status === "COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"
        && idEq(decoded.original_log,input.original_records.log) && decoded.native_acceptance === false);
  const transfers = new Map(), summaries = {}, names = new Set();
  let begins=0,chunks=0,completes=0;
  const logLines=input.originals.log.split("\n");
  for (let i=0;i<logLines.length;i++) {
    const match=logLines[i].match(/Z (ORIGINAL18_[A-Z0-9_]+) (\{.*\})$/);
    if(!match) continue;
    const marker=match[1], r=parse(match[2]);
    if(marker==="ORIGINAL18_NATIVE_RAW_BEGIN") {
      check("raw-begin:"+r.transfer,!transfers.has(r.transfer) && !names.has(r.member)
        && r.schema==="p196-original18-native-raw-export-file-v1" && r.raw_bytes_not_reserialized===true
        && !r.member.startsWith("/") && !r.member.split("/").some(x=>x===".."||x==="."||!x)
        && Number.isSafeInteger(r.record.bytes) && r.record.bytes>=0
        && r.chunk_bytes===49152 && r.chunks===Math.ceil(r.record.bytes/r.chunk_bytes));
      names.add(r.member);transfers.set(r.transfer,{begin:r,begin_line:i+1,parts:[],offset:0,done:false});begins++;
    } else if(marker==="ORIGINAL18_NATIVE_RAW_CHUNK") {
      const t=transfers.get(r.transfer);
      check("raw-chunk-order:"+r.transfer+":"+r.number,!!t && !t.done && r.member===t.begin.member
        && r.schema==="p196-original18-native-raw-export-chunk-v1" && r.number===t.parts.length
        && r.offset===t.offset && idEq(r.file_record,t.begin.record));
      const data=U.decodeCanonicalBase64(r.base64,U.LIMITS.logical_record_bytes);
      check("raw-chunk-bytes:"+r.transfer+":"+r.number,idEq(U.rawIdentity(data),r.chunk_record)
        && data.length===Math.min(t.begin.chunk_bytes,t.begin.record.bytes-t.offset));
      t.parts.push(data);t.offset+=data.length;chunks++;
    } else if(marker==="ORIGINAL18_NATIVE_RAW_COMPLETE") {
      const t=transfers.get(r.transfer);
      check("raw-complete:"+r.transfer,!!t && !t.done && eq(r,t.begin)
        && t.parts.length===r.chunks && t.offset===r.record.bytes);
      t.done=true;t.complete_line=i+1;completes++;
    } else {
      if(!summaries[marker])summaries[marker]=[];
      summaries[marker].push(r);
    }
  }
  check("exact86-87-86-transfers",begins===86 && chunks===87 && completes===86 && transfers.size===86);
  check("decoder-no-missing-or-errors",decoded.file_count===86 && decoded.begin_records===86
        && decoded.chunk_records===87 && decoded.complete_records===86
        && decoded.incomplete_transfers.length===0 && decoded.missing_members.length===0 && decoded.errors.length===0);
  const files={}, rawRecords={}, rawIdentitySet={}, decodedByName=new Map(decoded.files.map(f=>[f.member,f]));
  check("decoder-exact86-unique",decoded.files.length===86 && decodedByName.size===86);
  let total=0,empty=0;
  for(const t of transfers.values()) {
    const all=new Uint8Array(t.offset);let offset=0;
    for(const part of t.parts){all.set(part,offset);offset+=part.length;}
    const actual=U.rawIdentity(all), d=decodedByName.get(t.begin.member);
    check("whole-raw-member:"+t.begin.member,t.done && !!d && idEq(actual,t.begin.record)
      && idEq(actual,d.record) && d.transfer===t.begin.transfer && d.begin_line===t.begin_line
      && d.complete_line===t.complete_line && U.equalBytes(all,U.decodeCanonicalBase64(d.base64,U.LIMITS.logical_record_bytes)));
    const text=U.utf8Decode(all);
    files[t.begin.member]={raw:text,value:t.begin.member.endsWith(".json")?parse(text):null};
    rawRecords[t.begin.member]=actual;rawIdentitySet[t.begin.member]=pin(actual);
    total+=all.length;if(all.length===0)empty++;
  }
  check("raw-byte-total-and14-empty",total===1254953 && decoded.raw_bytes===total && empty===14);
  const rows=scope.targets.slice(2), stageNames=[], expectedMembers=new Set([
    "attempt-result.json","continuation-acceptance.json","retained302-validation.json",
    "retained311-validation.json","compiler-before-native.json","compiler-after-native.json"]);
  for(let i=0;i<12;i++){
    const name=String(15+i).padStart(2,"0")+"-"+["compile","replay","audit"][i%3];stageNames.push(name);
    expectedMembers.add("stage-inputs/"+name+".json");expectedMembers.add("stage-results/"+name+".json");
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])
      expectedMembers.add("stages/"+name+"/"+tail);
  }
  for(const phase of ["before-native","after-native"])for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])
    expectedMembers.add("stages/compiler-"+phase+"/"+tail);
  check("exact-attempted-evidence-closure86",eq([...expectedMembers].sort(),Object.keys(files).sort()));
  const f=n=>files[n].value, raw=n=>files[n].raw;
  const a=f("continuation-acceptance.json"), attempt=f("attempt-result.json"), v302=f("retained302-validation.json"),v311=f("retained311-validation.json");
  const status="FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX";
  check("actual-source-base-run-job",a.source_commit===source.source_commit && a.base_commit===source.base_commit
    && a.run_id===source.run_id && a.job_id===source.job_id && a.attempt===1);
  check("full4-5-69-acceptance",a.schema==="p196-original18-retained311-continuation-acceptance-v1" && a.status===status
    && a.fresh_module_count===4 && a.fresh_full_endpoint_count===5 && a.fresh_explicit_arguments===69
    && a.fresh_same_object_replays===4 && rows.length===4
    && rows.reduce((s,r)=>s+r.full_statements.length,0)===5
    && rows.flatMap(r=>r.full_statements).reduce((s,r)=>s+r.explicit_arguments,0)===69);
  check("accepted-prefix-not-rerun",a.retained_prefix_recompilations===0 && a.retained_prefix_replays===0
    && a.retained_prefix_imported_audit_reruns===0 && v302.current_compilations===0
    && v302.current_replays===0 && v311.current_compilations===0 && v311.current_replays===0
    && v311.current_full_audit_runs===0 && v302.partial_failed_object_admitted===false
    && v311.partial_failed_object_admitted===false);
  check("zero-ledger-provider-trace",a.canonical_ledger_entries_added===0 && a.trace_synthesized===false
    && a.provider_requests_by_component===0 && a.infrastructure_new_mathematical_credit===0
    && a.whole_genuine_ledger_unchanged===true && a.whole_original295_and_R95_archives_retained_inside302===true);
  check("genuine-ledger-original295-preserved",idEq(a.whole_genuine_current295_ledger,source.genuine_ledger)
    && eq(a.whole_genuine_current295_ledger,v311.whole_genuine_current295_ledger)
    && eq(a.whole_genuine_current295_ledger,v302.retained_original295_whole_ledger));
  check("actual314-transport-distinct-from-native311",a.whole_current_diagnostic_carrier.bytes===source.parent314_carrier.bytes && a.whole_current_diagnostic_carrier.sha256===source.parent314_carrier.sha256
    && v311.original_source_commit===prior.source_commit && v311.original_run_id===prior.run_id
    && v311.original_job_id===prior.job_id && v311.root_partial_admission===input.original_records.prior311_admission.computed_git_blob);
  const before=a.current_object_epoch_before, after=a.current_object_epoch_after;
  const known=Object.fromEntries(Object.entries(prior.retained_context).filter(([p])=>p.endsWith(".olean"))
    .map(([p,r])=>[p.slice(0,-6).replaceAll("/","."),r]));
  check("exact21-to25-module-set",keys(before).length===21 && keys(after).length===25
    && eq(keys(before),keys(known)) && eq(keys(after),scope.source_nodes.map(r=>r.module).sort()));
  check("retained311-restoration-epoch",eq(v311.retained_current_object_epoch,before));
  check("retained302-restoration-epoch20",keys(v302.retained_current_object_epoch).length===20
    && Object.entries(v302.retained_current_object_epoch).every(([m,r])=>eq(r,before[m])));
  for(const [module,record] of Object.entries(before))
    check("retained-object:"+module,idEq(record,known[module]) && eq(record,after[module]));
  const texts={};
  for(const r of scope.source_nodes)texts[r.context_path]=pin(r);
  for(const r of [...scope.infrastructure,...scope.targets])texts[r.context_audit]=pin(r.audit_execution || r.audit);
  const initialExpected=[...Object.keys(texts),...Object.keys(before).map(m=>m.replaceAll(".","/")+".olean")].sort();
  const finalExpected=[...Object.keys(texts),...Object.keys(after).map(m=>m.replaceAll(".","/")+".olean")].sort();
  const first=f("stage-results/15-compile.json").context_before,final=a.final_context_records;
  check("literal-last-audit-print-append",input.originals.last_execution_audit === input.originals.last_original_audit + rows[3].audit_print_suffix && idEq(identity(input.originals.last_original_audit),rows[3].audit) && idEq(identity(input.originals.last_execution_audit),rows[3].audit_execution));
  check("exact56-to60-context-closure",initialExpected.length===56 && finalExpected.length===60
    && eq(keys(first),initialExpected) && eq(keys(final),finalExpected));
  for(const [path,p] of Object.entries(texts))
    check("literal-source-or-audit:"+path,idEq(first[path],p) && eq(first[path],final[path]));
  check("no-synthetic-context-files",finalExpected.every(p=>!p.includes("kernel-replay-ok")&&!p.endsWith(".trace")&&!p.endsWith(".hash")));
  for(const [m,r] of Object.entries(before))
    check("initial-object-context:"+m,eq(first[m.replaceAll(".","/")+".olean"],r));
  for(const [m,r] of Object.entries(after))
    check("final-object-context:"+m,eq(final[m.replaceAll(".","/")+".olean"],r));
  const context="/home/runner/work/_temp/p196-original18-standalone/context";
  const runtime="/home/runner/work/_temp/p196-original18-retained314-r95-runtime";
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const officialChecker=runtime+"/"+scope.runtime.checker_relative_path;
  const lean=runtime+"/"+scope.runtime.lean_relative_path;
  const allowed=[...scope.allowed_axioms].sort();
  function observed(text) {
    const out={};const re=/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g;let m;
    while((m=re.exec(text))){if(out[m[1]])throw Error("duplicate axiom line");out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();}
    return out;
  }
  function process(name,expectedCommand,cap) {
    const start=f("stages/"+name+"/started.json"),p=f("stages/"+name+"/process-result.json");
    check("process-success:"+name,p.status==="PASS" && p.returncode===0 && p.timed_out===false
      && p.interrupted_signal===null && p.stream_limit_exceeded===false && p.raw_streams_complete===true
      && p.residual_group_after_leader_exit===false && p.cleanup_error===null && p.failure===null && p.warning_seen===false);
    check("process-command:"+name,eq(p.command,expectedCommand) && eq(start.command,expectedCommand)
      && p.cwd===context && start.cwd===context && p.source_commit===source.source_commit && p.name===name);
    check("process-start-join:"+name,Object.keys(start).filter(k=>!["schema","status"].includes(k)).every(k=>eq(start[k],p[k])));
    check("process-resources:"+name,p.default_stack_unchanged===true && p.virtual_memory_bytes===8589934592
      && p.cpu_affinity.length===1 && num(p.timeout_seconds)>0 && num(p.timeout_seconds)<=cap
      && num(p.elapsed_seconds)>=0 && num(p.elapsed_seconds)<num(p.timeout_seconds)
      && num(p.aggregate_wall_seconds)<1800 && num(p.cpu_remaining_seconds)>0
      && num(p.cpu_remaining_seconds)<=1800);
    check("process-environment:"+name,p.environment.LEAN_PATH===context
      && p.environment.LEAN_SYSROOT===runtime+"/runtime/toolchain"
      && p.environment.LEAN_NUM_THREADS==="1" && p.environment.KERNEL_REPLAY_JOBS==="1"
      && p.environment.KERNEL_REPLAY_BATCH_SIZE==="1" && p.environment.LC_ALL==="C");
    check("exact-raw-stream-join:"+name,idEq(p.stdout,rawRecords["stages/"+name+"/stdout.bin"])
      && idEq(p.stderr,rawRecords["stages/"+name+"/stderr.bin"])
      && raw("stages/"+name+"/stderr.bin")===""
      && !/\bwarning\s*:|declaration uses ['"]sorry/i.test(raw("stages/"+name+"/stdout.bin")));
    const summariesHere=(summaries.ORIGINAL18_PROCESS||[]).filter(r=>r.name===name);
    check("process-console-summary:"+name,summariesHere.length===1 && summariesHere[0].status==="PASS"
      && summariesHere[0].returncode===0 && eq(summariesHere[0].stdout,p.stdout)
      && eq(summariesHere[0].stderr,p.stderr));
    return p;
  }
  let last=first;const perModule=[];
  for(let ri=0;ri<rows.length;ri++){
    const row=rows[ri],results=[];
    for(let offset=0;offset<3;offset++){
      const number=15+3*ri+offset,kind=["compile","replay","audit"][offset],name=number+"-"+kind;
      const r=f("stage-results/"+name+".json"),i=f("stage-inputs/"+name+".json");
      const expectedCommand=kind==="compile"?[lean,...flags,"--root="+context,"-o",row.context_object,row.context_source]:
        kind==="replay"?[officialChecker,"-v",row.module]:[lean,...flags,"--root="+context,row.context_audit];
      const p=process(name,expectedCommand,kind==="audit"?60:1800);
      check("stage-receipt:"+name,r.schema==="p196-original18-native-stage-v1" && r.status==="PASS"
        && r.kind===kind && r.module===row.module && r.classification==="NEW_SOURCE"
        && r.error===null && eq(r.process,p) && eq(r.command,expectedCommand)
        && r.canonical_replay_key===null && r.ledger_written===false && r.trace_synthesized===false);
      check("stage-input-join:"+name,i.module===row.module && i.classification==="NEW_SOURCE"
        && eq(i.context_before,r.context_before) && eq(i.direct_dependency_objects,r.direct_dependency_objects)
        && eq(i.source,r.context_before[row.context_source])
        && i.full_interface_count===(kind==="audit"?row.full_statements.length:null));
      check("stage-source-pin:"+name,idEq(i.source,row) && idEq(r.context_before[row.context_audit],row.audit_execution || row.audit));
      check("stage-sequential-context:"+name,eq(last,r.context_before));
      const dependencies=Object.fromEntries(row.imports.map(m=>[m,r.context_before[m.replaceAll(".","/")+".olean"]]));
      check("exact-direct-dependencies:"+name,eq(r.direct_dependency_objects,dependencies));
      if(kind==="compile") {
        check("single-new-object:"+name,eq(keys(r.context_after),[...keys(r.context_before),row.context_object].sort())
          && !r.context_before[row.context_object] && r.context_after[row.context_object].bytes>0
          && Object.entries(r.context_before).every(([path,v])=>eq(v,r.context_after[path])));
      } else check("same-object-context:"+name,eq(r.context_after,r.context_before));
      if(kind==="replay")check("official-replay-report:"+name,r.observed_axioms===null
        && raw("stages/"+name+"/stdout.bin")==="replaying "+row.module+"\n");
      else {
        const expectedEndpoints=kind==="compile"?row.source_axiom_endpoints:row.full_statements.map(s=>s.endpoint);
        const ax=observed(raw("stages/"+name+"/stdout.bin"));
        check("complete-standard-axioms:"+name,eq(keys(ax),[...expectedEndpoints].sort())
          && Object.values(ax).every(v=>eq(v,allowed)) && eq(ax,r.observed_axioms));
      }
      last=r.context_after;results.push(r);
      const declared=a.current_stage_records[number-15];
      check("acceptance-stage-record:"+name,declared.name===name && declared.kind===kind
        && declared.module===row.module && declared.status==="PASS"
        && idEq(declared.record,rawRecords["stage-results/"+name+".json"]));
    }
    const accepted=a.fresh_modules[row.module],object=results[0].context_after[row.context_object];
    check("full-public-interface:"+row.module,accepted.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
      && idEq(accepted.source,row) && eq(accepted.endpoints,row.endpoints)
      && eq(accepted.full_statements,row.full_statements) && eq(accepted.object,object)
      && eq(after[row.module],object) && eq(accepted.observed_axioms,results[0].observed_axioms)
      && eq(accepted.observed_axioms,results[2].observed_axioms)
      && accepted.canonical_replay_key===null && accepted.ledger_written===false && accepted.trace===null);
    perModule.push({module:row.module,source:pin(row),audit:pin(row.audit),execution_audit:pin(row.audit_execution || row.audit),object:pin(object),
      full_endpoints:row.endpoints,explicit_arguments:row.full_statements.map(s=>s.explicit_arguments),
      stages:stageNames.slice(3*ri,3*ri+3),canonical_replay_key:null,ledger_written:false,trace:null});
  }
  check("last-audit-equals-complete-final60",eq(last,final));
  for(const phase of ["before-native","after-native"]) {
    const name="compiler-"+phase,p=process(name,[lean,"--version"],30),r=f(name+".json");
    check("strict-compiler:"+phase,r.schema==="p196-original18-exact-compiler-observation-v1"
      && r.status==="EXACT_VERSION_PASSED" && r.phase===phase && r.version===scope.runtime.expected_version
      && r.stderr_used_for_version===false && eq(r.process,p) && eq(r.command,p.command)
      && raw("stages/"+name+"/stdout.bin").trim()===scope.runtime.expected_version
      && r.lean_identity.sha256===scope.runtime.lean_sha256
      && eq(r,a.compiler_observations[phase]));
  }
  check("same-exact-compiler-epoch",eq(f("compiler-before-native.json").lean_identity,f("compiler-after-native.json").lean_identity));
  check("native-attempt-closes-success",attempt.schema==="p196-original18-retained311-attempt-result-v1"
    && attempt.status===status && attempt.failure===null && attempt.last_started_stage==="compiler-after-native"
    && eq(attempt.current_stage_records,a.current_stage_records)
    && eq([...attempt.fresh_accepted_modules].sort(),rows.map(r=>r.module).sort())
    && attempt.raw_export_errors.length===0 && attempt.canonical_ledger_written===false
    && attempt.provider_requests_by_component===0 && num(attempt.aggregate_wall_seconds)<1800);
  check("one-native-attempt-console-summary",(summaries.ORIGINAL18_CONTINUATION_ATTEMPT||[]).length===1
    && eq(summaries.ORIGINAL18_CONTINUATION_ATTEMPT[0],attempt));
  check("four-module-acceptance-object-set",eq(keys(a.fresh_modules),rows.map(r=>r.module).sort())
    && eq(a.current_stage_records.map(r=>r.name),stageNames)
    && Object.entries(attempt.present_output_objects).every(([m,r])=>eq(r,after[m])));
  const summary=(summaries.ORIGINAL18_NATIVE_RAW_SUMMARY||[])[0];
  check("final-lossless-export-summary",(summaries.ORIGINAL18_NATIVE_RAW_SUMMARY||[]).length===1
    && summary.file_count===86 && eq(keys(summary.files),Object.keys(rawRecords).sort())
    && Object.entries(summary.files).every(([m,r])=>idEq(r,rawRecords[m]))
    && summary.all_expected_attempt_files_present===true && summary.missing_expected_files.length===0
    && summary.full_raw_originals_remain_in_artifact===true && summary.native_acceptance_claimed_by_exporter===false);
  check("acceptance-precedes-its-own-export",Object.keys(a.raw_native_file_exports).length===84
    && !a.raw_native_file_exports["continuation-acceptance.json"]
    && !a.raw_native_file_exports["attempt-result.json"]
    && Object.entries(a.raw_native_file_exports).every(([m,r])=>idEq(r,rawRecords[m])));
  const custody=(summaries.ORIGINAL18_REMAINING4_CUSTODY||[])[0];
  check("whole-current-custody-summary",(summaries.ORIGINAL18_REMAINING4_CUSTODY||[]).length===1
    && custody.status==="COMPLETE_OUTPUT_INVENTORY" && custody.files===812 && custody.custody_errors===0
    && custody.unverified_files===0 && custody.whole_current_carrier_verified===true
    && custody.native_acceptance===false && custody.fallback_child_upload_required===false
    && idEq(custody.binding_record,source.output_binding)
    && eq(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
  check("selected-host-source-gate-visible",input.originals.log.includes('= "cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"')
    && input.originals.log.includes('= "6d47eab85ce419b9deb1276663e1b27b66cbde16"')
    && input.originals.log.includes(" "+source.source_commit+"\n"));
  check("frozen-resource-policy",eq(scope.limits,host.native_limits)
    && input.originals.engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
  return {
    schema:"p196-original317-independent-native-review-result-v1",status:"PASS_SCOPED_NATIVE4_FULL5_69",
    check_count:checks.length,checks,observed:{...source,raw_members:86,raw_chunks:87,raw_bytes:total,empty_members:14,
      native_stages:12,compiler_observations:2,retained_objects:21,final_objects:25,final_context_files:60,
      source_compiles:4,same_object_replays:4,full_audit_files:4,full_endpoints:5,explicit_arguments:69,
      accepted_prefix_recompilations:0,accepted_prefix_replays:0,accepted_prefix_full_audits:0,
      canonical_ledger_entries_added:0,trace_synthesized:false,aggregate_native_wall_seconds:num(a.aggregate_wall_seconds)},
    modules:perModule,acceptance_raw:rawRecords["continuation-acceptance.json"],
    complete_raw_identity_inventory:rawRecords,
    final25_objects:Object.fromEntries(Object.entries(after).map(([m,r])=>[m,pin(r)])),
    final60_context:Object.fromEntries(Object.entries(final).map(([m,r])=>[m,pin(r)])),
    boundaries:{proof_reexecution_by_reviewer:false,provider_log_archive_requests_by_reviewer:0,
      current_artifact_payload_acquired:false,current_artifact_binding_body_held:false,
      acceptance_scope:"Only the four exact modules and five full statements/69 arguments validated here.",
      prior_authority:"The retained21 sources/objects are joined to existing scoped311 authority; no duplicate mathematical credit.",
      no_global_P196_claim:true}
  };
}
