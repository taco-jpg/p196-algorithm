"use strict";
function verifyN4SpatialRetry332(input, U) {
  const checks = [];
  const check = (id, value, detail) => {
    checks.push({id, pass: !!value, detail: detail || null});
    if (!value) throw new Error("Failed focused check: " + id);
  };
  const stable = x => Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" :
    x && typeof x === "object" ? "{" + Object.keys(x).sort().map(k => JSON.stringify(k)+":"+stable(x[k])).join(",") + "}" : JSON.stringify(x);
  const eq = (a,b) => stable(a) === stable(b);
  const pin = r => ({bytes:r.bytes, sha256:r.sha256, git_blob:r.git_blob || r.computed_git_blob});
  const record = raw => pin(U.rawIdentity(U.utf8Encode(raw, U.LIMITS.logical_record_bytes)));
  const identity = (raw, expected) => eq(record(raw), pin(expected));
  const json = s => JSON.parse(s);
  const lossless = s => U.parseLosslessJSON(s).value;
  const literal = x => x && typeof x === "object" && typeof x.source === "string" ? x.source : String(x);
  const omit = (o, keys) => Object.fromEntries(Object.entries(o).filter(([k]) => !keys.includes(k)));
  const F = path => { const f=input.files.find(x=>x.path===path); if(!f)throw Error(path); return f; };
  const P = path => { const p=input.inverse.pairs.find(x=>x.path===path); if(!p)throw Error(path); return p; };
  const E = name => { const e=input.evidence.find(x=>x.name===name); if(!e)throw Error(name); return e; };
  const once = (s,a,b) => {const at=s.indexOf(a);if(at<0||s.indexOf(a,at+a.length)>=0)throw Error("nonunique source span");return s.slice(0,at)+b+s.slice(at+a.length);};
  const functionBody = (s,name,ordinal=0) => {
    const r=new RegExp("^([ ]*)def "+name+"\\([^\\n]*\\):","gm");
    let m,n=0;
    while((m=r.exec(s))){if(n++!==ordinal)continue;const rest=s.slice(r.lastIndex),q=new RegExp("^ {0,"+m[1].length+"}(?:def |class |if __name__)","m").exec(rest);return s.slice(m.index,q?r.lastIndex+q.index:s.length).trimEnd();}
    return null;
  };
  const decimal = s => {s=String(s);if(!/^\d+(?:\.\d+)?$/.test(s))throw Error("decimal");const p=s.split(".");return [BigInt(p.join("")),10n**BigInt((p[1]||"").length)];};
  const sumEq = (a,b,c) => {const [an,ad]=decimal(a),[bn,bd]=decimal(b),[cn,cd]=decimal(c);return (an*bd+bn*ad)*cd===cn*ad*bd;};
  const less = (a,b) => {const [an,ad]=decimal(a),[bn,bd]=decimal(b);return an*bd<bn*ad;};
  check("source-only-input",input.schema==="p196-n4-spatial-after332-focused-source-input-v1" && input.status==="SOURCE_ONLY_NATIVE_PENDING_OWNER358_295_PENDING");
  check("no-old-suite-or-runtime-execution",input.inherited215_83_executed===false && input.inherited375_500_84_103_executed===false && input.Python_executed===false && input.Python_AST_executed===false && input.Lean_executed===false && input.full50_acceptance_verifier_executed===false);
  check("no-provider-ref-workflow",input.provider_requests===0 && input.ref_mutations===0 && input.workflow_mutations===0);
  check("future-unbound",Object.values(input.future).every(v=>v===null));
  check("complete-thirteen-files",input.files.length===13 && input.inverse.pairs.length===13 && new Set(input.files.map(f=>f.path)).size===13);
  check("byte-utility",identity(input.utility.body,input.utility.record) && pin(input.utility.record).git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  let stages=0, changed=0;
  for (const p of input.inverse.pairs) {
    let value=p.before.body, reverse=p.after.body, ok=identity(value,p.before.record) && identity(reverse,p.after.record);
    for (const s of p.stages) {
      ok=ok && identity(value,s.before_record) && value.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before
        && U.utf8Encode(value.slice(0,s.offset_utf16),U.LIMITS.logical_record_bytes).length===s.offset_utf8;
      value=value.slice(0,s.offset_utf16)+s.after+value.slice(s.offset_utf16+s.before.length);
      ok=ok && identity(value,s.after_record);
    }
    for (const s of [...p.stages].reverse()) {
      ok=ok && reverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after;
      reverse=reverse.slice(0,s.offset_utf16)+s.before+reverse.slice(s.offset_utf16+s.after.length);
    }
    ok=ok && value===p.after.body && reverse===p.before.body && F(p.path).body===p.after.body && identity(F(p.path).body,F(p.path).record);
    check("whole-pair-forward-inverse:"+p.path,ok);
    stages+=p.stages.length; if(p.stages.length)changed++;
  }
  check("exact-inverse-counts",eq(input.inverse.counts,{pairs:13,changed:7,literal:6,stages:29,positions:29}) && stages===29 && changed===7);
  check("whole-inverse-identity",identity(JSON.stringify(input.inverse,null,2)+"\n",input.inverse_record));
  const requiredEvidence = {
    repair_review:"91f4a14e5598935944e299d91e472d0d5b3ad6c4",
    repair_inverse:"5d72b9eda51879fc14647c48916300dbe81f265e",
    raw_index:"ec43d14244938dd83a2b6283fecf16da9d8037e8",
    attempt:"cd789522383861922e2476d3729533ee18c8c9fc",
    process:"e502467a3a1b719e87f95a5e23673aabd07ab52c",
    stdout:"b5872097c431e4d19609651059f2dd5c0fa53d57",
    partial_ilean:"d9c2693acc1482bc040e249d16c40a84748ce44f",
    old_index:"6a9fd39790d284b165d69d12d66eac497415e5c7",
    "original326/attempt-result.json":"58d74fffb588e31aab24a6eef639bf4e9677758e",
    "original326/stages/01-compile/process-result.json":"ac2b94b1799574ada26a6436a8b709ba57ef8347",
    historical_failed673_source:"673f66619f52acd35fedf116da3c52bd00d17335"
  };
  check("exact-evidence-set",eq(input.evidence.map(e=>e.name).sort(),Object.keys(requiredEvidence).sort()));
  for(const [name,git] of Object.entries(requiredEvidence))check("actual-saved-evidence:"+name,identity(E(name).body,E(name).record)&&pin(E(name).record).git_blob===git);
  const S=json(F("scope.json").body), oldS=json(P("scope.json").before.body), H=S.retry_history, B=S.retry_budget;
  const n4=S.targets[0], spatial=S.targets[1], C=F("fresh2.py").body, oldC=P("fresh2.py").before.body;
  const n4Source=F(n4.source.path), n4Before=P(n4.source.path).before.body, R=json(E("repair_inverse").body);
  check("selected-N4-source",pin(n4Source.record).git_blob==="5dd4d8a14d85fcec21b4215b821cff01521bc6c1" && pin(n4Source.record).bytes===4834 && pin(P(n4.source.path).before.record).git_blob==="3d02955862ed2cd7ce231e2959026833ff5b79ff");
  let repair=once(n4Before,"theorem one_six_high_third_forces_fourth_at_least_seven\n",R.helpers+"theorem one_six_high_third_forces_fourth_at_least_seven\n");
  repair=once(repair,R.oldFirst,R.newFirst);repair=once(repair,R.oldDelayed,R.newDelayed);
  check("Root-supplied-three-region-repair-only",repair===n4Source.body && P(n4.source.path).stages.length===3);
  check("repair-review-bound",json(E("repair_review").body).new_source.git_blob===pin(n4Source.record).git_blob && H.root_source_repair_review.git_blob===requiredEvidence.repair_review && H.exact_source_repair_inverse.git_blob===requiredEvidence.repair_inverse);
  check("new-proof-not-claimed-accepted",n4.source_native_acceptance===null && H.selected_source_native_acceptance===null && H.source_owner358_review===null && H.source_independent295_review===null && n4.source_repair_peer===null && n4.source_owner_review===null);
  check("owner-review-pending-explicit",H.current_source_review_status==="REQUESTED_PENDING_NO_SYNTHETIC_APPROVAL" && n4.source_repair_owner_review_status==="OWNER358_AND_INDEPENDENT295_REQUESTED_PENDING");
  check("public-N4-header-literal",n4Source.body.includes(n4.full_statements[0].public_header+" := by") && n4Before.includes(n4.full_statements[0].public_header+" := by") && eq(n4.full_statements,oldS.targets[0].full_statements));
  check("source-imports-and-print-stay",n4Source.body.split("\n")[0]===n4Before.split("\n")[0] && n4Source.body.includes("#print axioms one_six_high_third_forces_fourth_at_least_seven") && !/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(n4Source.body));
  const samePaths=input.inverse.pairs.filter(p=>p.stages.length===0).map(p=>p.path);
  check("six-literal-source-audit-helper-copies",samePaths.length===6 && samePaths.includes(spatial.source.path) && samePaths.includes(n4.audit.path) && samePaths.includes(spatial.audit.path) && samePaths.filter(p=>p.startsWith("helpers/")).length===3);
  for(const row of S.targets){
    check("target-byte-rows:"+row.module,identity(F(row.source.path).body,row.source)&&identity(F(row.audit.path).body,row.audit)&&eq(pin(row),pin(row.source)));
    check("full-interface:"+row.module,row.full_statements.length===1 && F(row.audit.path).body.includes(row.full_statements[0].full_header+row.full_statements[0].header_delimiter) && F(row.audit.path).body.includes(row.full_statements[0].full_call));
    check("owner-limits:"+row.module,eq(row.stage_limits,{wall_seconds:1200,cpu_seconds:1200})&&eq(row.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3}));
  }
  check("fixed-public-scope",eq(S.counts,oldS.counts)&&S.counts.fresh_modules===2&&S.counts.new_full_endpoints===2&&S.counts.explicit_arguments===16&&S.counts.native_stages===6&&S.counts.initial_context_files===64&&S.counts.final_context_objects===27&&S.counts.final_context_files===66);
  check("full7-and-full9",eq(S.targets.map(t=>t.full_statements[0].explicit_arguments),[7,9]));
  check("spatial-entire-row-literal",eq(spatial,oldS.targets[1]) && spatial.git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30");
  check("N4-unchanged-native-contract",eq(omit(n4,["bytes","sha256","git_blob","source","selected_repair_packet","source_repair_peer","source_owner_review","source_repair_root_review","source_repair_owner_review_status","prior_native_debit"]),omit(oldS.targets[0],["bytes","sha256","git_blob","source","selected_repair_packet","source_repair_peer","source_owner_review","prior_native_debit"])));
  check("scope-other-fields-literal",eq(omit(S,["status","targets","fixed_input_files","qualification","retry_history","retry_budget"]),omit(oldS,["status","targets","fixed_input_files","qualification","retry_history","retry_budget"])));
  check("three-other-fixed-inputs-literal",eq(S.fixed_input_files.slice(1),oldS.fixed_input_files.slice(1))&&eq(pin(S.fixed_input_files[0].record),pin(n4.source)));
  check("Foundation-only-no-infrastructure",S.dependency_closure.length===1&&S.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums"&&S.infrastructure.length===0&&S.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
  check("exact-R95-and-parent25-60-retained",eq(S.runtime,oldS.runtime)&&eq(S.parent_context,oldS.parent_context)&&eq(S.parent_contract,oldS.parent_contract)&&eq(S.admitted_parent,oldS.admitted_parent)&&S.counts.retained_parent_objects===25&&S.counts.retained_parent_context_files===60);
  check("original-resource-caps-literal",eq(S.limits,oldS.limits)&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3&&S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.default_stack_unchanged===true);
  check("original326-history-literal",eq(H.historical326,oldS.retry_history)&&eq(H.historical326_budget,oldS.retry_budget));
  const A=lossless(E("attempt").body), Q=lossless(E("process").body), I=lossless(E("partial_ilean").body), X=H.exact_observed_decimal_literals, O=A.module_budget_observations[n4.module];
  check("genuine332-execution",A.source_commit==="e16548c460a6e3a26790c438d5351ca219e93dad"&&A.base_commit==="09611c0f147f6101d21ac1796c6f7911b26f99ee"&&A.run_id===52063688850&&A.job_id===160982308720&&A.attempt===1&&eq(H.original_execution,{source_commit:A.source_commit,base_commit:A.base_commit,run_id:A.run_id,job_id:A.job_id,attempt:A.attempt}));
  check("genuine332-failed-first-compile",A.status==="FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"&&A.completed_stage_records.length===1&&A.completed_stage_records[0].name==="01-compile"&&A.completed_stage_records[0].status==="FAILED"&&Object.keys(A.accepted_fresh_modules).length===0&&Q.returncode===1&&Q.timed_out===false);
  check("no-spatial-or-full50-acceptance",Object.keys(A.module_budget_observations).length===1&&H.original_outcome.spatial_started===false&&H.original_outcome.accepted_fresh_modules===0&&H.original_outcome.full50_acceptance_gate_executed===false&&Object.keys(A.present_fresh_objects).length===0);
  check("raw14-qualified",json(E("raw_index").body).count===14&&json(E("raw_index").body).native_acceptance===false&&json(E("raw_index").body).errors.length===0);
  for(const [name,member] of [["attempt","attempt-result.json"],["process","stages/01-compile/process-result.json"],["stdout","stages/01-compile/stdout.bin"],["partial_ilean","n4-ilean-original.json"]]){
    const row=json(E("raw_index").body).files.find(f=>f.member===member);
    check("raw-index-member:"+name,!!row&&eq(pin(row.record),pin(E(name).record)));
  }
  check("stdout-and-process-identity",eq(pin(Q.stdout),pin(E("stdout").record))&&E("stdout").body.includes(":71:4: error: omega")&&E("stdout").body.includes(":76:60: error: omega")&&E("stdout").body.includes("sorryAx"));
  check("partial-ilean-diagnostic-only",I.status==="FAILED_OR_PARTIAL_COMPILER_OUTPUT"&&I.record.bytes===20451&&I.source.git_blob==="3d02955862ed2cd7ce231e2959026833ff5b79ff"&&I.Foundation_ilean_created===false&&I.part_of_strict_context===false&&I.separate_mathematical_credit===0&&H.original_outcome.partial_ilean_is_acceptance===false);
  check("same-real-minus-i-command",eq(I.command,Q.command)&&Q.command.includes("-i")&&Q.command.includes("-DwarningAsError=true")&&Q.command.includes("-DautoImplicit=false")&&Q.command.includes("-DElab.async=false")&&Q.command.includes("-j1"));
  const observed = {
    compile_elapsed_seconds:literal(Q.elapsed_seconds),
    module_current_wall_including_stage_evidence_seconds:literal(O.wall_elapsed_including_stage_evidence_seconds),
    module_current_measured_child_cpu_seconds:literal(O.measured_child_cpu_seconds),
    module_charged_wall_including_original326_seconds:literal(O.charged_native_wall_seconds),
    module_charged_cpu_including_original326_seconds:literal(O.charged_native_cpu_seconds),
    current_attempt_aggregate_wall_seconds:literal(A.aggregate_native_wall_seconds),
    start_child_user_seconds:literal(O.start_child_user_seconds),
    start_child_system_seconds:literal(O.start_child_system_seconds),
    start_aggregate_wall_seconds:literal(O.start_aggregate_wall_seconds)
  };
  check("all-actual-decimal-tokens-literal",eq(X,observed));
  check("exact332-prior326-history-observed",eq(A.prior_native_history,oldS.retry_history)&&eq(A.prior_native_budget_debits,oldS.retry_budget));
  check("actual332-module-prior-cost-already-included",eq(O.prior_native_debit,oldS.targets[0].prior_native_debit)&&sumEq("2",X.module_current_wall_including_stage_evidence_seconds,X.module_charged_wall_including_original326_seconds)&&sumEq("1",X.module_current_measured_child_cpu_seconds,X.module_charged_cpu_including_original326_seconds));
  check("cumulative-module6-3-covers-receipt",less(X.module_charged_wall_including_original326_seconds,"6")&&less(X.module_charged_cpu_including_original326_seconds,"3")&&eq(B.per_module_debits,[{module:n4.module,wall_seconds:6,cpu_seconds:3},{module:spatial.module,wall_seconds:0,cpu_seconds:0}]));
  check("target-debits-coupled",eq(S.targets.map(t=>t.prior_native_debit),B.per_module_debits));
  check("aggregate-wall-preserves-prior10",sumEq(X.current_attempt_aggregate_wall_seconds,"10","24.328417961")&&less("24.328417961","25")&&B.aggregate_debit.wall_seconds===25);
  check("aggregate-CPU25-is-explicit-nonmeasurement",B.aggregate_debit.cpu_seconds===25&&B.aggregate_cpu_exact_measurement===null&&B.aggregate_cpu_debit_is_nonmeasurement===true&&B.aggregate_cpu_bound_basis.includes("no complete aggregate CPU measurement"));
  check("no-reset-or-double-count-qualification",B.current_and_prior_share_original_caps===true&&B.no_reset_between_stages===true&&B.module_wall_bound_basis.includes("without charging original326 twice")&&B.module_cpu_bound_basis.includes("without charging original326 twice"));
  const A326=lossless(E("original326/attempt-result.json").body),Q326=lossless(E("original326/stages/01-compile/process-result.json").body);
  const O326=A326.module_budget_observations[n4.module],X326=oldS.retry_history.exact_observed_decimal_literals;
  check("exact-original326-costs-still-present",literal(Q326.elapsed_seconds)===X326.compile_elapsed_seconds&&literal(O326.measured_child_cpu_seconds)===X326.module_measured_child_cpu_seconds&&literal(O326.wall_elapsed_including_stage_evidence_seconds)===X326.module_wall_including_stage_evidence_seconds&&literal(A326.aggregate_native_wall_seconds)===X326.attempt_aggregate_wall_seconds);
  check("earlier-spatial-UNKNOWN-no-reset",H.historical326.prior_spatial_failure.exit_code===-9&&H.historical326.prior_spatial_failure.elapsed_seconds_literal==="28.735116752002796"&&H.historical326.prior_spatial_failure.cause==="UNKNOWN"&&H.historical326.prior_spatial_failure.local_owner_charge_reset===false&&B.earlier_spatial_minus_nine_charge_reset===false&&B.spatial_zero_debit_covers_only_unstarted326_and332===true);
  for(const name of ["local_module","check_binding","exact_paths","prepare","process","auxiliary_unchanged","export","close_receipt","observed_compiler","main"]){
    const b=functionBody(C,name),a=functionBody(oldC,name);
    check("literal-inherited-function:"+name,!!a&&a===b);
  }
  const newRemaining=functionBody(C,"remaining",1),oldRemaining=functionBody(oldC,"remaining",1);
  check("remaining-arithmetic-literal-except-labels",newRemaining===oldRemaining.replaceAll("Original326 plus current","Original326/332 plus current"));
  check("aggregate-debit-before-native-remaining",newRemaining.includes('wall -= prior["wall_seconds"]')&&newRemaining.includes('cpu -= prior["cpu_seconds"]')&&newRemaining.indexOf('wall -= prior["wall_seconds"]')<newRemaining.indexOf('module = getattr'));
  check("module-debit-before-current-measurement",newRemaining.includes('module["native_wall_seconds"] - prior_module["wall_seconds"]')&&newRemaining.includes('module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu'));
  const oldRun=functionBody(oldC,"run"),newRun=functionBody(C,"run");
  const a='                "prior_original326_attempt": self.scope["retry_history"]["original_attempt_record"],';
  const b='                "prior_original326_attempt": self.scope["retry_history"]["historical326"]["original_attempt_record"],\n                "prior_original332_attempt": self.scope["retry_history"]["original_attempt_record"],';
  check("six-stage-run-only-adds-accurate-prior-provenance",newRun===once(oldRun,a,b));
  check("remaining-checks-before-success-stay",newRun.split("self.remaining()").length===oldRun.split("self.remaining()").length&&newRun.includes('for kind in ("compile", "replay", "audit")'));
  check("fixed-cumulative-load-guards",C.includes('"p196-n4-spatial-original326-and332-prior-debit-v1"')&&C.includes('"aggregate_debit"] == {"wall_seconds": 25, "cpu_seconds": 25}')&&C.includes('"wall_seconds": 6, "cpu_seconds": 3}')&&C.includes('"aggregate_cpu_exact_measurement"] is None')&&C.includes('"aggregate_cpu_debit_is_nonmeasurement"] is True'));
  check("failed-history-load-guards",C.includes('history["historical326"]["original_outcome"]["accepted_fresh_modules"] == 0')&&C.includes('history["original_outcome"]["spatial_started"] is False')&&C.includes('history["historical326_budget"]["aggregate_debit"] == {"wall_seconds": 10, "cpu_seconds": 1}')&&C.includes('history["historical326"]["prior_spatial_failure"]["local_owner_charge_reset"] is False'));
  const sourceLine=C.split("\n").find(s=>s.startsWith("SPEC = "));
  check("controller-pins-complete-scope",eq(json(sourceLine.slice(7)),pin(F("scope.json").record)));
  const BI=json(F("run-binding.inactive.json").body),BO=json(P("run-binding.inactive.json").before.body);
  check("binding-only-pins-change",eq(omit(BI,["controller_record","scope_record"]),omit(BO,["controller_record","scope_record"]))&&eq(BI.controller_record,pin(F("fresh2.py").record))&&eq(BI.scope_record,pin(F("scope.json").record)));
  check("all-execution-fields-null",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody"].every(k=>BI[k]===null));
  check("compact-authority-still-null",S.future_compact_authority===null&&S.future_current_execution===null&&BI.compact_parent.artifact_id===null&&BI.compact_parent.archive_record===null);
  const API=json(F("API.json").body),oldAPI=json(P("API.json").before.body),K=json(F("Contract.json").body),oldK=json(P("Contract.json").before.body);
  check("API-only-current-source-and-provenance",eq(omit(API,["status","targets","retry_provenance"]),omit(oldAPI,["status","targets","retry_provenance"]))&&eq(API.targets[1],oldAPI.targets[1])&&eq(omit(API.targets[0],["source","prior_native_debit"]),omit(oldAPI.targets[0],["source","prior_native_debit"])));
  check("API-source-debit-coupling",eq(API.targets[0].source,n4.source)&&eq(API.targets[0].prior_native_debit,n4.prior_native_debit)&&eq(API.retry_provenance.historical326,oldAPI.retry_provenance));
  check("API-ordered-six-stages-literal",eq(API.ordered_stages,oldAPI.ordered_stages)&&API.ordered_stages.length===6);
  check("contract-resource-and-parent-authority-literal",eq(K.scope,oldK.scope)&&eq(K.limits,oldK.limits)&&eq(K.strict_engine,oldK.strict_engine)&&eq(K.ilean,oldK.ilean)&&eq(K.parent_authority,oldK.parent_authority)&&eq(K.spatial_history,oldK.spatial_history));
  check("contract-current-component-pins",K.runtime_files.length===10&&K.runtime_files.every(f=>eq(pin(f.record),pin(F(f.path).record)))&&K.directory===input.directory);
  check("contract-history-and-budget-match",eq(K.retry_history,H)&&eq(K.retry_budget,B)&&K.baseline.controller==="a28b31b54072046def6b68ccf7a9bbf61a966e19"&&K.baseline.scope==="03d79e54bf631bbcd67315577418bbf428cd5405");
  check("contract-future-host-and-owner-reviews-pending",K.owner_reservations.N4.repair_review===null&&K.owner_reservations.N4.repair_peer===null&&eq(K.owner_reservations.N4.current_reviewers,[358,295])&&K.carrier_plan.host_authored_here===false&&["future_current_carrier","future_run","future_base","future_source","future_job"].every(k=>K.carrier_plan[k]===null));
  check("separate-six-source-and-A0-no-mutation",K.carrier_plan.six_source_component_changed===false&&K.carrier_plan.six_source_current_retry_component==="7fa42f5262ccbeef66223392b1532c8e54a31b1a"&&input.files.every(f=>!f.path.includes("AZero")&&!f.path.includes("SixthOne")));
  check("static-source-review-qualified",F("Notes.md").body.includes("Static source/data checking is not Python, AST or Lean execution.")&&F("Notes.md").body.includes("nonmeasurement"));
  return {
    schema:"p196-n4-spatial-after332-focused-source-checks-v1",
    status:"PASS_SOURCE_ONLY_OWNER_REVIEW_AND_NATIVE_PENDING",
    passed:checks.length,failed:0,checks,
    scope:{modules:2,endpoints:2,args:16,arities:[7,9],stages:6,parent:[25,60],initial_files:64,final:[27,66]},
    inverse:input.inverse.counts,
    source:pin(n4Source.record),
    prior_cumulative_module_debit:{wall:6,cpu:3},
    prior_cumulative_aggregate_debit:{wall:25,cpu:25,cpu_measurement:false},
    runtime_executed:false,Python_AST_executed:false,
    inherited_verifiers_executed:[],provider_requests:0,ref_mutations:0,
    future_execution:null,owner358_review:null,independent295_review:null
  };
}

