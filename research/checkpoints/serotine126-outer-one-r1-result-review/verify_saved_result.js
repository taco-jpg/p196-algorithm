
// Read-only verification of three already-saved Git text objects.
// Caller supplies texts, exact expected bindings, and pure hash helpers.
// No network, filesystem, subprocess, Lean, artifact, or original endpoint API.
function sortedValue(x) {
  if (Array.isArray(x)) return x.map(sortedValue);
  if (x && typeof x === "object") return Object.fromEntries(Object.keys(x).sort().map(k => [k, sortedValue(x[k])]));
  return x;
}
function sameValue(a,b) { return JSON.stringify(sortedValue(a)) === JSON.stringify(sortedValue(b)); }
function verifySavedOuterOneResult(texts, expected, H) {
  const checks=[];
  function check(id, ok, detail) { checks.push({id,status:ok?"PASS":"FAIL",detail}); }
  for (const role of ["receipt","log","scope"]) {
    const pin=H.pin(texts[role]), want=expected.inputs.find(x=>x.key===role);
    check("saved."+role+".exact",pin.bytes===want.bytes&&pin.sha256===want.sha256&&pin.git_blob_sha1===want.git_blob_sha1,
      "Complete saved text matches its immutable byte/SHA/Git binding.");
  }
  const receipt=JSON.parse(texts.receipt),scope=JSON.parse(texts.scope);
  const lines=texts.log.replace(/^\uFEFF/,"").split(/\r?\n/).map(x=>x.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z /,""));
  const stages=[],accepted=[];
  for(let i=0;i<lines.length;i++) {
    if(lines[i].startsWith("R95_HEAD117_STAGE ")) stages.push({line:i+1,value:JSON.parse(lines[i].slice("R95_HEAD117_STAGE ".length))});
    if(lines[i].startsWith("R95_HEAD117_MODULE_ACCEPTED ")) accepted.push({line:i+1,value:JSON.parse(lines[i].slice("R95_HEAD117_MODULE_ACCEPTED ".length))});
  }
  check("identity",sameValue(receipt.identity,expected.identity),"Run, job, attempt and actual checkout head match the requested original.");
  check("job.completed.success",receipt.original_job_status==="completed"&&receipt.original_job_conclusion==="success","The saved terminal receipt reports a completed successful job.");
  check("log.hash.bound",receipt.terminal_log_sha256===H.sha256(texts.log),"Receipt binds this complete saved original terminal.");
  check("stages.six",stages.length===6&&receipt.stages.length===6,"Exactly six native stage records.");
  check("stages.original.receipt",sameValue(stages.map(x=>x.value),receipt.stages),"Every original transcript stage equals the saved receipt.");
  check("acceptances.two",accepted.length===2&&receipt.accepted.length===2,"Exactly two complete module acceptances.");
  check("acceptances.original.receipt",sameValue(accepted.map(x=>x.value),receipt.accepted),"Every module acceptance is independently extracted from the original transcript.");
  check("stage.order",sameValue(stages.map(x=>x.value.name),["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"]),"Both modules follow compile, official same-object replay, full imported audit.");
  check("receipt.counts",receipt.full_cohort_native_acceptance===true&&receipt.native_stage_count===6&&receipt.accepted_module_count===2&&receipt.accepted_endpoint_count===6&&receipt.failed_stages.length===0,"Full two/six/six cohort, no partial result.");
  check("scope.frozen.snapshot",scope.status==="FROZEN"&&scope.source_commit===expected.source_snapshot&&scope.activation_base===expected.prepared_final,"Actual frozen scope binds the reviewed core and final inactive packet.");
  check("scope.control.pins",scope.root_control_review.commit===expected.root_control_review&&scope.independent_control_review.commit===expected.independent_control_review&&sameValue(scope.root_control_review,receipt.root_control_review)&&sameValue(scope.independent_control_review,receipt.independent_control_review),"Actual approvals and receipt refer to the genuine R1 controls.");
  const withoutFreeze=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!expected.freeze_fields.includes(k)));
  check("scope.nonfreeze.exact",sameValue(withoutFreeze(scope),withoutFreeze(expected.prepared_scope)),"Every non-freeze field equals the reviewed prepared scope.");
  check("source.snapshot",receipt.source_snapshot===expected.source_snapshot&&receipt.prepared_final===expected.prepared_final,"No source/contract snapshot substitution.");
  check("source.pairs",sameValue(receipt.source_pairs.map(x=>({module:x.module,source_commit:x.source_commit,source_path:x.source_path,source_sha256:x.source_sha256,audit_commit:x.audit_commit,audit_path:x.audit_path,audit_sha256:x.audit_sha256,genuine_review:x.genuine_review})),scope.targets.map(t=>({module:t.module,source_commit:t.source_origin_commit,source_path:t.source_origin_path,source_sha256:t.source_sha256,audit_commit:t.audit_origin_commit,audit_path:t.audit_origin_path,audit_sha256:t.audit_sha256,genuine_review:t.original_source_review}))),"Both roles bind the actual ac73 repair pair and genuine source reviews.");
  const hashes=Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256]));
  const outputs=[],timing=[];
  for(let i=0;i<stages.length;i++) {
    const event=stages[i],s=event.value,slot=Math.floor(i/3),kind=["compile","replay","audit"][i%3],target=scope.targets[slot],prefix="stage."+s.name;
    check(prefix+".identity",s.module===target.module&&s.kind===kind,"The native stage addresses the exact selected module.");
    check(prefix+".pass",s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&s.failure===null&&!s.warning_seen,"Successful process, no timeout, interruption, warning, or integrity failure.");
    check(prefix+".sources",sameValue(s.source_hashes_before,hashes)&&sameValue(s.source_hashes_after,hashes),"Both exact source hashes remain unchanged throughout every stage.");
    const prev=[...stages,...accepted].filter(x=>x.line<event.line).sort((a,b)=>b.line-a.line)[0];
    let body=lines.slice(prev?prev.line:0,event.line-1);
    if(!prev) { const start=body.findIndex(x=>x.startsWith("'P196.")||x.startsWith("replaying P196.")); body=body.slice(start); }
    if(body[body.length-1]==="")body.pop();
    const raw=body.join("\n")+"\n";
    check(prefix+".stdout.hash",H.sha256(raw)===s.log_sha256,"Timestamp-stripped original stdout, minus only the controller's print separator, matches the recorded stage-log hash.");
    const stageRecord={...s};delete stageRecord.name;
    const serial=JSON.stringify(sortedValue(stageRecord),null,2)+"\n";
    const ar=accepted[slot].value.stage_receipts.find(x=>x.name===s.name);
    check(prefix+".receipt.hash",!!ar&&ar.status==="PASS"&&H.sha256(serial)===ar.sha256,"Exact sorted Python record serialization; the transport-only name is excluded.");
    check(prefix+".resources",s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.aggregate_wall_seconds<=1200,"The recorded one-CPU/8-GiB/1200-second policy is preserved.");
    check(prefix+".elapsed.order",s.elapsed_seconds>=0&&s.aggregate_wall_seconds>=s.elapsed_seconds&&(i===0||s.aggregate_wall_seconds>=stages[i-1].value.aggregate_wall_seconds),"Stage and aggregate times are nonnegative and ordered.");
    const command=s.command;
    if(kind==="compile") check(prefix+".command",command[0].endsWith("/runtime/toolchain/bin/lean")&&sameValue(command.slice(1),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","-o",target.module.replace(/\./g,"/")+".olean",target.module.replace(/\./g,"/")+".lean"]),"Strict compilation of only the new target.");
    if(kind==="replay") check(prefix+".command",command[0].endsWith("/runtime/checker/.lake/build/bin/lean4checker")&&sameValue(command.slice(1),["-v",target.module])&&command[0]===accepted[slot].value.checker.path,"Official standalone checker addresses the same module.");
    if(kind==="audit") check(prefix+".command",command[0].endsWith("/runtime/toolchain/bin/lean")&&sameValue(command.slice(1),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","ImportedAudit"+(slot+1)+".lean"]),"Complete imported audit compiled under the same strict flags.");
    if(kind!=="compile") check(prefix+".same.objects",sameValue(s.object_hashes_before,s.object_hashes_after),"Replay/audit changes no compiled object.");
    else check(prefix+".only.new.object",s.object_hashes_before[target.module]===null&&sameValue(s.object_hashes_after[target.module],accepted[slot].value.object)&&scope.targets.filter(x=>x.module!==target.module).every(x=>sameValue(s.object_hashes_before[x.module],s.object_hashes_after[x.module])),"Only this target's original compile creates its object.");
    const deps=slot===0?{[expected.foundation.module]:expected.foundation.object}:{[scope.targets[0].module]:accepted[0].value.object};
    check(prefix+".dependencies",sameValue(s.direct_dependency_bindings,deps),"Foundation original, or already accepted same-cohort OuterOne object, is the exact direct import.");
    check(prefix+".context",s.dependency_context_sha256===stages[0].value.dependency_context_sha256,"One restored dependency context remains bound across all stages.");
    const ax=[...raw.matchAll(/'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()}));
    if(kind!=="replay") {
      check(prefix+".full.endpoint.output",sameValue(ax.map(x=>x.endpoint),target.endpoints),"Every selected endpoint appears in both source compile and imported audit output.");
      check(prefix+".axioms",ax.every(x=>x.axioms.every(a=>expected.allowed_axioms.includes(a))&&sameValue(x.axioms,accepted[slot].value.observed_axioms[x.endpoint])),"Only the permitted standard axioms; compile and audit outputs agree with acceptance.");
    } else check(prefix+".replay.output",raw==="replaying "+target.module+"\n","The original checker confirms this exact module.");
    outputs.push({name:s.name,first_line:prev?prev.line+1:event.line-body.length-1,last_line:event.line-1,bytes:H.utf8(raw).length,sha256:H.sha256(raw),axioms:ax});
    timing.push({stage:s.name,elapsed_seconds:s.elapsed_seconds,aggregate_wall_seconds:s.aggregate_wall_seconds,receipt_line:event.line});
  }
  for(let i=0;i<accepted.length;i++) {
    const e=accepted[i],a=e.value,t=scope.targets[i],ss=stages.slice(3*i,3*i+3).map(x=>x.value),prefix="accepted."+i;
    check(prefix+".order",e.line>stages[3*i+2].line&&(i===accepted.length-1||e.line<stages[3*i+3].line),"Full acceptance occurs after audit and before compiling any dependent target.");
    check(prefix+".identity",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.module===t.module&&a.source_commit===expected.identity.head&&a.original_source_packet_commit===expected.source_snapshot,"Original acceptance is tied to the actual activation and reviewed core.");
    check(prefix+".source",a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes,"Exact selected paired source, not a later repair.");
    check(prefix+".full.types",sameValue(a.endpoints,t.endpoints)&&a.explicit_imported_types===t.endpoints.length&&sameValue(Object.keys(a.observed_axioms).sort(),[...t.endpoints].sort()),"All four/two complete imported endpoint types are accepted.");
    check(prefix+".object.chain",ss.every(s=>sameValue(s.object_hashes_after[t.module],a.object))&&sameValue(ss[1].object_hashes_before[t.module],a.object)&&sameValue(ss[2].object_hashes_before[t.module],a.object),"The compile-produced object is identical across both later stages.");
    check(prefix+".no.old.reexecution",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0,"The original records claim no old dependency build, replay, or new mathematical credit.");
    check(prefix+".no.synthetic.ledger",a.trace===null&&a.canonical_replay_key===null&&!a.canonical_verifier_invoked&&!a.ledger_written,"Standalone acceptance retains null trace/key and no invented canonical ledger.");
    check(prefix+".checker",a.checker.sha256===expected.checker_sha256&&a.checker.path===ss[1].command[0],"Recorded checker binding is consistent with the unchanged reviewed original-runtime restoration.");
  }
  check("no.old.native.stage",stages.every(x=>scope.targets.some(t=>t.module===x.value.module))&&receipt.accepted_dependency_reexecution_count===0&&scope.old_builds===0&&scope.old_replays===0,"Only six new-target processes are recorded; Foundation is restored.");
  check("original.acquisition.boundary",receipt.original_log_acquisitions===1&&receipt.original_artifact_payload_acquisitions===0&&receipt.artifact_payload_status==="UNREAD_PROVIDER_METADATA_ONLY","Saved receipt preserves once-acquired original log and unread artifact payloads.");
  check("global.uses.accepted.outer",sameValue(stages[3].value.object_hashes_before[scope.targets[0].module],accepted[0].value.object),"Global starts with the already accepted original OuterOne object.");
  return {schema:"p196-r126-saved-native-result-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,stage_order:stages.map(x=>({line:x.line,name:x.value.name})),acceptance_order:accepted.map(x=>({line:x.line,module:x.value.module})),stage_output_hashes:outputs,timing,accepted:accepted.map(x=>x.value),artifact_payload_bytes_verified:false,original_endpoint_requests:0,native_processes_started:0};
}
