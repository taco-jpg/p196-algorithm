function verifyNativeTranscript(raw, scope, identity, utilities) {
  const checks = [];
  const check = (name, pass, details = {}) => {
    checks.push({name, pass: !!pass, ...details});
    if (!pass) throw new Error("Native transcript mismatch: " + name);
  };
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const sorted = value => Array.isArray(value) ? value.map(sorted) :
    value && typeof value === "object" ?
      Object.fromEntries(Object.keys(value).sort().map(k => [k, sorted(value[k])])) : value;
  const pyRecord = value => JSON.stringify(sorted(value), null, 2).replace(/[\u007f-\uffff]/g,
    ch => "\\u" + ch.charCodeAt(0).toString(16).padStart(4,"0")) + "\n";
  const collect = marker => raw.split("\n").flatMap(line => {
    const p=line.indexOf(marker);
    return p < 0 ? [] : [JSON.parse(line.slice(p+marker.length).trim())];
  });
  const stages=collect("R95_HEAD117_STAGE ");
  const accepted=collect("R95_HEAD117_MODULE_ACCEPTED ");
  check("no_duplicate_stage_names", new Set(stages.map(s=>s.name)).size===stages.length);
  check("no_duplicate_acceptance", new Set(accepted.map(s=>s.module)).size===accepted.length);
  const expected=scope.targets.flatMap((t,i)=>["compile","replay","audit"].map(kind=>({
    name:String(i+1).padStart(2,"0")+"-"+kind,kind,module:t.module,target:t})));
  check("stage_count_bounded",stages.length<=expected.length);
  const sourceHashes=Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256]));
  const allObjects={};
  const stagePins={};
  for(let i=0;i<stages.length;i++) {
    const s=stages[i],e=expected[i],t=e.target;
    check(s.name+"_ordered_identity",s.name===e.name&&s.kind===e.kind&&s.module===e.module);
    const receipt={...s};delete receipt.name;
    stagePins[s.name]=utilities.sha256(utilities.utf8encode(pyRecord(receipt)));
    if(s.status!=="PASS") continue;
    check(s.name+"_clean_exit",s.returncode===0&&!s.timed_out&&!s.interrupted&&s.failure===null&&!s.warning_seen);
    check(s.name+"_strict_resources",s.address_space_limit_bytes===8*1024**3&&s.cpu_affinity.length===1);
    check(s.name+"_single_thread",s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
    check(s.name+"_source_before",equal(sorted(s.source_hashes_before),sorted(sourceHashes)));
    check(s.name+"_source_after",equal(sorted(s.source_hashes_after),sorted(sourceHashes)));
    check(s.name+"_dependency_names",equal(Object.keys(s.direct_dependency_bindings).sort(),[...t.imports].sort()));
    for(const dep of t.imports) if(allObjects[dep])
      check(s.name+"_produced_dependency_"+dep,equal(s.direct_dependency_bindings[dep],allObjects[dep]));
    for(const module of Object.keys(sourceHashes)) if(s.kind!=="compile"||module!==s.module)
      check(s.name+"_unchanged_object_"+module,equal(s.object_hashes_before[module],s.object_hashes_after[module]));
    if(s.kind==="compile") {
      check(s.name+"_fresh_object",s.object_hashes_before[s.module]===null&&s.object_hashes_after[s.module]!==null);
      check(s.name+"_strict_compiler",s.command.includes("-DwarningAsError=true")&&s.command.includes("-o"));
      allObjects[s.module]=s.object_hashes_after[s.module];
    } else {
      check(s.name+"_same_object",equal(s.object_hashes_before[s.module],allObjects[s.module])&&equal(s.object_hashes_after[s.module],allObjects[s.module]));
      check(s.name+"_command",s.kind==="replay" ? s.command.length===3&&s.command[1]==="-v"&&s.command[2]===s.module : s.command.includes("-DwarningAsError=true"));
    }
  }
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  for(let i=0;i<accepted.length;i++) {
    const a=accepted[i],t=scope.targets[i];
    check(a.module+"_acceptance_order",a.module===t.module);
    check(a.module+"_actual_heads",a.source_commit===identity.head&&a.original_source_packet_commit===scope.source_commit);
    check(a.module+"_accepted_status",a.status==="STANDALONE_ACCEPTED_MODULE");
    check(a.module+"_source",a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes);
    check(a.module+"_exact_endpoints",equal(a.endpoints,t.endpoints)&&a.explicit_imported_types===t.endpoints.length);
    check(a.module+"_axiom_coverage",equal(Object.keys(a.observed_axioms).sort(),[...t.endpoints].sort()));
    check(a.module+"_allowed_axioms",Object.values(a.observed_axioms).every(xs=>xs.every(x=>allowed.has(x))));
    check(a.module+"_same_accepted_object",equal(a.object,allObjects[a.module]));
    check(a.module+"_three_receipts",a.stage_receipts.length===3);
    for(let j=0;j<3;j++) {
      const receipt=a.stage_receipts[j],s=stages[i*3+j];
      check(a.module+"_receipt_"+j,s&&s.status==="PASS"&&receipt.name===s.name&&receipt.status==="PASS"&&receipt.sha256===stagePins[s.name]);
      check(a.module+"_context_"+j,s.dependency_context_sha256===a.dependency_context_sha256);
    }
    check(a.module+"_no_old_native_work",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0);
    check(a.module+"_standalone_boundary",a.canonical_verifier_invoked===false&&a.ledger_written===false&&a.trace===null&&a.canonical_replay_key===null);
  }
  const allAccepted=accepted.length===scope.targets.length&&stages.length===expected.length&&stages.every(s=>s.status==="PASS");
  return {schema:"p196-root95-original-native-transcript-review-v1",
    identity, stages, accepted, checks, checks_passed:checks.length,
    checks_failed:0, full_cohort_native_acceptance:allAccepted,
    native_stage_count:stages.length, accepted_module_count:accepted.length,
    accepted_endpoint_count:accepted.reduce((n,a)=>n+a.endpoints.length,0),
    failed_stages:stages.filter(s=>s.status!=="PASS").map(s=>({name:s.name,module:s.module,status:s.status,returncode:s.returncode,failure:s.failure})),
    terminal_log_sha256:utilities.sha256(utilities.utf8encode(raw)),
    original196_status:"UNRESOLVED"};
}
