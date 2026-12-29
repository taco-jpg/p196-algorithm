function reviewProtectedHistory(files,H,record){
 const r=files["HOSTED_RUNNER.py"],o=files["history/original231_inputs/HOSTED_RUNNER.py"],d=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]);
 function span(s,a,b){const start=s.indexOf(a);if(start<0)throw Error(a);const end=b?s.indexOf(b,start+a.length):s.length;if(end<start)throw Error(b);return s.slice(start,end);}
 const spans=[
 ["closure-validation","def validate_closed_manifest(","\ndef parse_queries("],
 ["query-parser","def parse_queries(","\nclass Run"],
 ["budget-accounting","    def save(","\n    def remaining("],
 ["download","    def download(","\n    def native_environment("],
 ["environment","    def native_environment(","\n    def stop_group("],
 ["subprocess-stage","    def stage(","\n    def fetch_source("],
 ["restore-providers","    def restore_providers(","\n    def execute("],
 ["three-gate-execution","    def execute(","\n    def finalize("],
 ["leaf-error-hook","def emit_leaf_failure_excerpt(","\ndef emit_public_admitted_evidence("],
 ["optional-public-helper","def emit_public_admitted_evidence(","\ndef main("],
 ["main-finalize-placement","def main(",null]];
 for(const [label,a,b] of spans)record("protected-exact:"+label,span(r,a,b)===span(o,a,b));
 const schema=d.runner.groups.find(x=>x.label==="current native receipt schema"),success=d.runner.groups.find(x=>x.label==="current success label"),approval=d.runner.groups.find(x=>x.label==="fresh activation status");
 record("protected:report-init-only-schema",span(r,"    def __init__(","\n    def save(").split(schema.after).join(schema.before)===span(o,"    def __init__(","\n    def save("));
 record("protected:finalization-only-success-label",span(r,"    def finalize(","\ndef validate_activation(").split(success.after).join(success.before)===span(o,"    def finalize(","\ndef validate_activation("));
 record("protected:activation-only-scope-label",span(r,"def validate_activation(","\ndef emit_leaf_failure_excerpt(").split(approval.after).join(approval.before)===span(o,"def validate_activation(","\ndef emit_leaf_failure_excerpt("));
 record("helper:exact-approved-original",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
 record("hook:exact-approved-original",H.fingerprint(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
 const history=JSON.parse(files["CLOSED_231_FAILURE_HISTORY.json"]),a=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const events=[
 ["original231","failure/original231/LEAN_VERIFICATION.redacted.json","625078345715","625.078345715","FAILED_PARTIAL_0_ADMITTED","true"],
 ["first_preleaf","failure/preleaf231diag1/LEAN_VERIFICATION.original-public.json","20164131664","20.164131664","DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED","null"],
 ["diagnostic_retry","failure/diagnostic231transport02/LEAN_VERIFICATION.redacted.json","634730527989","634.730527989","DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED","true"]];
 for(const [name,path,ns,seconds,status,runtime] of events){
  const raw=files[path],pin=H.fingerprint(raw),e=history[name];
  record("failure-receipt-pin:"+name,pin.git_blob_sha1===e.complete_public_receipt.git_blob_sha1&&pin.sha256===e.complete_public_receipt.sha256&&pin.bytes===e.complete_public_receipt.bytes);
  const exactLine=s=>raw.split("\n").includes(s);
  record("failure-opaque-cost:"+name,exactLine('  "current_runner_charge_ns": '+ns+',')&&exactLine('  "current_runner_charge_seconds": "'+seconds+'",'));
  record("failure-no-admission:"+name,exactLine('  "accepted_modules": [],')&&exactLine('  "status": "'+status+'",')&&exactLine('  "runtime_inputs_unchanged": '+runtime+','));
  record("failure-charge-history-once:"+name,e.whole_original_wrapper_seconds===seconds||e.whole_seconds===seconds||e.whole_wrapper_seconds===seconds);
  record("failure-template-receipt-retained:"+name,a.prior_accounting.historical_evidence.some(x=>x.git_blob_sha1===pin.git_blob_sha1&&x.whole_seconds===seconds&&x.counted_once===true));
 }
 record("failure-distinct-complete-history",history.events_distinct===true&&history.all_three_already_counted_once===true&&history.leaf_charges_not_added_again===true&&history.raw_native_receipts_preserved_opaque===true);
 record("failure-no-diagnostic-object-credit",history.diagnostic_retry.marked_object_reusable===false&&history.first_preleaf.runtime_inputs_unchanged===null&&history.current_new_native_admission===null);
 const accounting=JSON.parse(files["CURRENT_PREPARATION_ACCOUNTING.json"]),late=JSON.parse(files["LATE_ROOT236_CLOSED_OBSERVATION.json"]);
 record("accounting:frozen-observation-not-operative",accounting.known_lower_bound_seconds==="7607.8796927499926"&&accounting.current_operative_ledger===null&&accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN");
 record("accounting:late236-reported-separately",late.new_Root_known_lower==="7638.6378165889926"&&late.original_observed_lower==="7607.8796927499926"&&late.original_frozen_controls_and_metadata_unchanged===true&&late.operative_ledger===null);
 const baseline=JSON.parse(files["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),peer=JSON.parse(files["reference/original231/CURRENT_CONTROL_REVIEW.json"]);
 record("baseline:actual-original231-three-gate-engine",baseline.actual_run===52538384018&&baseline.actual_head==="4dc14ebd313e94c5a01eec0aac34a47b38b7ef69"&&baseline.full_runner.git_blob_sha1===H.fingerprint(o).git_blob_sha1&&baseline.original_complete_three_gate_engine===true&&baseline.diagnostic_mode_used_as_admission_baseline===false);
 record("baseline:retained-genuine-control-authority",peer.approved_runner.git_blob_sha1===baseline.full_runner.git_blob_sha1&&peer.current_independent_comparisons===509&&peer.manual_assessments===16&&peer.current_failed===0);
}
