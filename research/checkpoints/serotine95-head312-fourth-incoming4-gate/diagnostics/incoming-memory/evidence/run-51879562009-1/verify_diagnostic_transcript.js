function verifyIncomingDiagnosticTranscript(raw, identity, manifest, U) {
  const checks = [];
  function check(name, value) { checks.push({name, pass: !!value}); return !!value; }
  const marker = "R95_INCOMING_DIAGNOSTIC_RESULT ";
  const lines = raw.split(/\r?\n/);
  const resultLines = lines.filter(line => line.includes(marker));
  const events = lines.filter(line => line.includes("R95_INCOMING_DIAGNOSTIC_PROGRESS ")).map(line => {
    const tag = "R95_INCOMING_DIAGNOSTIC_PROGRESS ";
    return JSON.parse(line.slice(line.indexOf(tag) + tag.length));
  });
  check("one_terminal_diagnostic_receipt", resultLines.length === 1);
  if (resultLines.length !== 1) return {
    schema: "p196-incoming20-diagnostic-transcript-review-v1",
    status: "NO_UNIQUE_DIAGNOSTIC_RECEIPT", identity, checks,
    accepted_module_count: 0, accepted_endpoint_count: 0,
    native_process_count: null, original_oom_localized: false,
    raw_log: {bytes: U.utf8encode(raw).length, sha256: U.sha256(U.utf8encode(raw))},
    qualification: "The terminal log does not establish a completed diagnostic receipt. No theorem acceptance or native success is inferred."
  };
  const line=resultLines[0], result=JSON.parse(line.slice(line.indexOf(marker)+marker.length));
  check("actual_activation_head", result.head===identity.head);
  check("exactly_one_native_process", result.native_process_count===1);
  for (const name of ["official_replay_count","imported_audit_count","accepted_module_count","accepted_endpoint_count","accepted_proof_reexecutions"]) check(name+"_zero",result[name]===0);
  check("theorem_acceptance_false",result.theorem_acceptance===false);
  for (const name of ["original_sources_unchanged","old_objects_unchanged","original_target_objects_absent"]) check(name,result[name]===true);
  check("elapsed_seconds_recorded",typeof result.elapsed_seconds==="number"&&result.elapsed_seconds>=0);
  check("compiler_log_bound",result.compiler_log&&/^[0-9a-f]{64}$/.test(result.compiler_log.sha256)&&Number.isSafeInteger(result.compiler_log.bytes));
  const expected=new Map(manifest.insertions.map(p=>{
    const quoted=p.text.match(/"((?:\\.|[^"\\])*)"\s*\n\n$/);
    const value=quoted?JSON.parse('"'+quoted[1]+'"'):null;
    return [value,p];
  }));
  check("last_marker_is_original_decl_or_done",result.last_declaration===null||expected.has(result.last_declaration));
  let ordinal=0, samplesOkay=true, sequenceOkay=true, previousSeconds=-1;
  const memoryPeak={};
  for(const sample of result.samples??[]) {
    samplesOkay &&= typeof sample.seconds==="number"&&sample.seconds>=previousSeconds;
    previousSeconds=sample.seconds;
    if(sample.marker!==null) {
      const p=expected.get(sample.marker);
      samplesOkay &&= !!p;
      if(p) {sequenceOkay &&= p.ordinal>=ordinal;ordinal=p.ordinal;}
    }
    for(const [key,value] of Object.entries(sample.memory??{})) {
      const m=String(value).match(/^(\d+)\s+kB$/);
      if(m)memoryPeak[key+"_kib"]=Math.max(memoryPeak[key+"_kib"]??0,Number(m[1]));
    }
  }
  check("sample_markers_and_times",samplesOkay);
  check("nondecreasing_declaration_markers",sequenceOkay);
  check("printed_progress_matches_receipt_events",JSON.stringify(events)===JSON.stringify(result.declaration_events));
  const last=expected.get(result.last_declaration)??null;
  const oom=raw.includes("INTERNAL PANIC: out of memory");
  check("status_matches_returncode",result.status===(result.returncode===0?"DIAGNOSTIC_COMPILE_FINISHED":"DIAGNOSTIC_COMPILE_FAILED"));
  if(result.returncode===0)check("successful_diagnostic_has_object",!!result.diagnostic_object);
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-incoming20-diagnostic-transcript-review-v1",
    status:failed.length?"DIAGNOSTIC_TRANSCRIPT_REVIEW_FAILED":"DIAGNOSTIC_TRANSCRIPT_VERIFIED",
    identity,checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,
    native_process_count:result.native_process_count,accepted_module_count:0,accepted_endpoint_count:0,
    raw_log:{bytes:U.utf8encode(raw).length,sha256:U.sha256(U.utf8encode(raw))},
    receipt:result,marked_compile_oom:oom,last_declaration:last,
    sampled_memory_peak:memoryPeak,progress_event_count:events.length,
    original_oom_localized:false,
    qualification:"This identifies the last top-level declaration reached by the marked copy under the original resource caps. Instrumentation does not prove the exact allocation site of the original uninstrumented OOM. The diagnostic accepts no theorem."
  };
}
