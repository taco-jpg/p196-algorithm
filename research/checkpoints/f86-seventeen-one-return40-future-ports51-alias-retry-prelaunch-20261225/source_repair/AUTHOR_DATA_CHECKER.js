function verifyFutureAliasRepair(files,H) {
const checks=[];const test=(name,ok)=>checks.push({name,pass:!!ok});
const delta=JSON.parse(files["SOURCE_DELTA.json"]),scope=JSON.parse(files["SOURCE_SCOPE.json"]),pub=JSON.parse(files["PUBLIC_TYPES.json"]);
const old=files["history/BeforeGeneric.lean.txt"],now=files["source/NineZeroLowFutureTransition.lean"];
const before=delta.replacement.before,after=delta.replacement.after;
test("unique-before",old.split(before).length===2);
test("unique-after",now.split(after).length===2);
test("whole-forward",old.replace(before,after)===now);
test("whole-inverse",now.replace(after,before)===old);
test("before-pin",H.canon(H.fingerprint(old))===H.canon(delta.before_source));
test("after-pin",H.canon(H.fingerprint(now))===H.canon(delta.after_source));
test("complete-headers-exact",H.canon(delta.complete_before_headers)===H.canon(delta.complete_after_headers));
for(const [p,pin] of Object.entries(delta.unchanged_files))test("unchanged:"+p,H.canon(H.fingerprint(files[p]))===H.canon(pin));
for(const [p,pin] of Object.entries(pub.files))test("current-file:"+p,H.canon(H.fingerprint(files[p]))===H.canon(pin));
test("literal-two-examples",(files["source/NineZeroLowFutureTransitionAudit.lean"].match(/^example\b/gm)||[]).length===2);
test("literal-zero-queries",!files["source/NineZeroLowFutureTransitionAudit.lean"].includes("#print axioms"));
test("bound-named-before-return",now.includes(after));
test("no-forbidden-proof-term",!/^\s*(?:axiom|opaque)\b|\bsorry\b|\badmit\b|\bsorryAx\b|unsafe|native_decide/m.test(now));
test("source-only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_executions===0&&scope.new_object===null&&!scope.native_acceptance&&!scope.control_approval);
test("no-history-rerun",scope.historical_suite_runs===0);
test("closed-first-failure",JSON.parse(files["history/CLOSED_SESSION.json"]).session===19283||JSON.parse(files["history/CLOSED_SESSION.json"]).exec_session_id===19283);
test("compile-log-exact-site",files["history/FIRST_COMPILE.log"].includes("NineZeroLowFutureTransition.lean:145:20: error: omega could not prove the goal:"));
test("retained-cumulative-cost",scope.cumulative_column_seconds==="921.7419381429926");
test("retained-full-interface-record",H.canon(H.fingerprint(files["reference/ORIGINAL_PUBLIC_INTERFACES.json"]))===H.canon(pub.original_full_interfaces_fingerprint));
return {schema:1,status:checks.every(c=>c.pass)?"PASS_SOURCE_ALIAS_BOUND_REPAIR_DATA":"FAIL",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_executions:0,historical_suite_runs:0};
}
