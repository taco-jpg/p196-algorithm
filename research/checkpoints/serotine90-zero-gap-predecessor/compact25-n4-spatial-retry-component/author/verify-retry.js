function verifyN4SpatialRetry(input, U) {
  const checks = [];
  function check(name, value) { checks.push({name, pass: !!value}); if (!value) throw Error(name); }
  function stable(x) { return !x || typeof x !== "object" ? x : Array.isArray(x) ? x.map(stable) : Object.fromEntries(Object.keys(x).sort().map(k => [k,stable(x[k])])); }
  function eq(a,b) { return JSON.stringify(stable(a)) === JSON.stringify(stable(b)); }
  function id(raw) { return U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)); }
  function pin(r) { return {bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob || r.computed_git_blob}; }
  function without(o,keys) { return Object.fromEntries(Object.entries(o).filter(([k]) => !keys.includes(k))); }
  const F = new Map(input.files.map(f => [f.path,f]));
  const P = new Map(input.inverse.pairs.map(p => [p.path,p]));
  const E = new Map(input.evidence.map(e => [e.name,e]));
  const json = p => JSON.parse(F.get(p).body);
  const old = p => JSON.parse(P.get(p).before.body);
  const ev = p => JSON.parse(E.get(p).body);
  check("source-only input", input.status === "SOURCE_ONLY_INACTIVE_RETRY_NO_EXECUTION");
  check("complete13 selected files and pairs", F.size === 13 && P.size === 13 && input.files.length === 13 && input.inverse.pairs.length === 13);
  check("whole inverse identity", eq(id(JSON.stringify(input.inverse,null,2)+"\n"),input.inverse_record));
  let stages = 0, literal = 0;
  for (const f of input.files) {
    const p = P.get(f.path);
    check("file identity "+f.path, eq(id(f.body),f.record));
    check("full before and after "+f.path, eq(id(p.before.body),p.before.record) && eq(id(p.after.body),p.after.record) && p.after.body === f.body);
    let raw = p.before.body;
    for (const s of p.stages) {
      check("position "+f.path+" "+s.label, eq(id(raw),s.before_record) && raw.slice(s.offset_utf16,s.offset_utf16+s.before.length) === s.before && U.utf8Encode(raw.slice(0,s.offset_utf16),U.LIMITS.logical_record_bytes).length === s.offset_utf8);
      raw = raw.slice(0,s.offset_utf16)+s.after+raw.slice(s.offset_utf16+s.before.length);
      check("stage identity "+f.path+" "+s.label, eq(id(raw),s.after_record));
      stages++;
    }
    check("forward "+f.path, raw === p.after.body);
    for (const s of [...p.stages].reverse()) {
      if (raw.slice(s.offset_utf16,s.offset_utf16+s.after.length) !== s.after) throw Error("reverse slice "+f.path);
      raw = raw.slice(0,s.offset_utf16)+s.before+raw.slice(s.offset_utf16+s.after.length);
    }
    check("inverse "+f.path, raw === p.before.body);
    if (!p.stages.length) literal++;
  }
  check("13 pairs22 spans six literal copies", stages === 22 && literal === 6 && eq(input.inverse.counts,{pairs:13,changed:7,literal:6,stages:22,positions:22}));
  for (const x of input.evidence) check("evidence identity "+x.name, eq(id(x.body),x.record));
  check("utility identity", eq(id(input.utility.body),input.utility.record));
  const S=json("scope.json"), B=old("scope.json"), A=json("API.json"), O=old("API.json");
  const C=F.get("fresh2.py").body, OC=P.get("fresh2.py").before.body;
  const bind=json("run-binding.inactive.json"), obind=old("run-binding.inactive.json");
  const K=json("Contract.json"), OK=old("Contract.json");
  const n4=S.targets[0], spatial=S.targets[1];
  check("selected repair3d029", n4.git_blob === "3d02955862ed2cd7ce231e2959026833ff5b79ff" && F.get(n4.source.path).record.computed_git_blob === n4.git_blob);
  check("old673f preserved", P.get(n4.source.path).before.record.computed_git_blob === "673f66619f52acd35fedf116da3c52bd00d17335");
  const changes=ev("exact_n4_three_span_repair").changes, ns=P.get(n4.source.path).stages;
  check("exact three reviewed insertions", ns.length === 3 && changes.every((r,j) => r.before === ns[j].before && r.after === ns[j].after));
  for (const path of [n4.audit.path,spatial.source.path,spatial.audit.path]) check("literal mathematical body "+path, F.get(path).body === P.get(path).before.body);
  check("exact full7 audit", n4.audit.git_blob === "aec016117c26f5c24601173be1af376c776f2804");
  check("exact spatial079314 and full9 audit", spatial.git_blob === "07931447f45f57d19d32a7da3333c0e3693cab30" && spatial.audit.git_blob === "a950288f604f1985e57e0dfbf9a7ebf030f76125");
  check("all source and audit pins", S.targets.every(t => eq(pin(F.get(t.source.path).record),pin(t.source)) && eq(pin(t),pin(t.source)) && eq(pin(F.get(t.audit.path).record),pin(t.audit))));
  check("fixed input map", S.fixed_input_files.every(x => eq(pin(F.get(x.path).record),pin(x.record))));
  const targetFields=["bytes","sha256","git_blob","source","selected_repair_packet","source_repair_peer","source_owner_review","source_current_owner","prior_native_debit"];
  check("N4 unchanged remaining target fields", eq(without(n4,targetFields),without(B.targets[0],targetFields)));
  check("spatial unchanged except explicit326 debit", eq(without(spatial,["prior_native_debit"]),B.targets[1]));
  check("all other scope fields literal", eq(without(S,["status","targets","fixed_input_files","qualification","retry_history","retry_budget"]),without(B,["status","targets","fixed_input_files","qualification"])));
  for (const k of ["counts","runtime","limits","helpers","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","dependency_closure","compact_producer","paths","preparation_limits"]) check("literal scope "+k,eq(S[k],B[k]));
  for (const f of input.files.filter(x => x.path.startsWith("helpers/"))) check("literal helper "+f.path, f.body === P.get(f.path).before.body);
  check("scope2/2/16/6", S.counts.fresh_modules === 2 && S.counts.new_full_endpoints === 2 && S.counts.explicit_arguments === 16 && S.counts.native_stages === 6);
  check("parent25/60 and final27/66", S.counts.retained_parent_objects === 25 && S.counts.retained_parent_context_files === 60 && S.counts.final_context_objects === 27 && S.counts.final_context_files === 66);
  for (let j=0;j<2;j++) {
    const a=A.targets[j], b=O.targets[j], h=a.full_statements[0];
    check("literal complete public interface "+j,eq(a.full_statements,b.full_statements) && eq(a.source_axiom_endpoints,b.source_axiom_endpoints));
    check("source full header "+j,F.get(a.source.path).body.includes(h.public_header+" := by"));
    check("audit full header and call "+j,F.get(a.audit.path).body.includes(h.full_header+h.header_delimiter) && F.get(a.audit.path).body.includes(h.full_call));
    check("full arity "+j,h.explicit_arguments === [7,9][j] && h.argument_names.length === [7,9][j]);
    check("API source/debit propagation "+j,eq(a.source,S.targets[j].source) && eq(a.audit,S.targets[j].audit) && eq(a.prior_native_debit,S.targets[j].prior_native_debit));
    check("stage and module caps "+j,eq(a.stage_limits,{wall_seconds:1200,cpu_seconds:1200}) && eq(a.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3}));
  }
  check("all other API fields literal",eq(without(A,["status","targets","retry_provenance"]),without(O,["status","targets"])));
  for (const k of ["scope","limits","strict_engine","ilean","parent_authority","no_execution_or_mutation"]) check("literal contract "+k,eq(K[k],OK[k]));
  check("scope pin in controller",C.includes("SPEC = "+JSON.stringify(pin(F.get("scope.json").record))));
  check("binding only two dependent pins",eq(without(bind,["controller_record","scope_record"]),without(obind,["controller_record","scope_record"])));
  check("binding selected scope and controller",eq(bind.scope_record,pin(F.get("scope.json").record)) && eq(bind.controller_record,pin(F.get("fresh2.py").record)));
  check("current execution NULL",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody"].every(k => bind[k] === null));
  check("current compact authority NULL",["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"].every(k => bind.compact_parent[k] === null));
  check("scope future authority NULL",S.future_compact_authority === null && S.future_current_execution === null);
  function block(raw,start,end) { const a=raw.indexOf(start), b=end?raw.indexOf(end,a):raw.length; if(a<0||b<0) throw Error("source boundary "+start); return raw.slice(a,b); }
  function method(raw,name) { const a=raw.indexOf("    def "+name+"(",raw.indexOf("class FreshTwo")); if(a<0) throw Error("method "+name); const b=raw.indexOf("\n    def ",a+8); return raw.slice(a,b<0?raw.indexOf("\n\ndef main",a):b); }
  check("entire CompactInput literal",block(C,"class CompactInput:","class FreshTwo") === block(OC,"class CompactInput:","class FreshTwo"));
  check("entire binding validator literal",block(C,"def check_binding(","class CompactInput:") === block(OC,"def check_binding(","class CompactInput:"));
  check("entire main cleanup literal",block(C,"def main():") === block(OC,"def main():"));
  for (const n of ["auxiliary_unchanged","process","export","validate_parent_receipt","prepare","observed_compiler"]) check("literal native method "+n,method(C,n) === method(OC,n));
  check("fourteen controller spans",P.get("fresh2.py").stages.length === 14);
  check("unchanged six stage invocation",C.includes('for kind in ("compile", "replay", "audit"):') && C.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")'));
  check("N4 real ilean command and preservation literal",method(C,"process").includes('command[-1:-1] = ["-i", str(path)]') && method(C,"process").includes('record["bytes"] > 0') && method(C,"process").includes('path.chmod(0o444)'));
  check("no new native process call",(C.match(/super\(\)\.process/g)||[]).length === (OC.match(/super\(\)\.process/g)||[]).length);
  const H=S.retry_history, R=S.retry_budget;
  check("exact conservative prior debits",eq(R.per_module_debits,[{module:n4.module,wall_seconds:2,cpu_seconds:1},{module:spatial.module,wall_seconds:0,cpu_seconds:0}]) && eq(R.aggregate_debit,{wall_seconds:10,cpu_seconds:1}));
  check("frozen debit guard",C.includes('"wall_seconds": 10, "cpu_seconds": 1') && C.includes('{"module": spec["targets"][0]["module"], "wall_seconds": 2, "cpu_seconds": 1}'));
  check("aggregate debit enforced before processes",C.includes('wall -= prior["wall_seconds"]') && C.includes('cpu -= prior["cpu_seconds"]') && C.includes('require(wall > 0, "Original326 plus current aggregate wall budget exhausted")') && C.includes('require(cpu >= 1, "Original326 plus current aggregate CPU budget exhausted")'));
  check("module wall debit enforced",C.includes('module["native_wall_seconds"] - prior_module["wall_seconds"]') && C.includes('- (time.monotonic() - self.module_started)'));
  check("module CPU debit enforced",C.includes('module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu'));
  check("one module start before all three stages",method(C,"run").indexOf('self.module_started = time.monotonic()') < method(C,"run").indexOf('for kind in ("compile", "replay", "audit")'));
  check("current plus prior module charge recorded",C.includes('"charged_native_wall_seconds": self.active_module_debit["wall_seconds"] + wall_elapsed') && C.includes('"charged_native_cpu_seconds": self.active_module_debit["cpu_seconds"] + cpu_elapsed'));
  check("prior costs in success and failure originals",(C.match(/"prior_native_history": self\.scope\["retry_history"\]/g)||[]).length === 2 && (C.match(/"prior_native_budget_debits": self\.scope\["retry_budget"\]/g)||[]).length === 2);
  const attempt=ev("original326/attempt-result.json"), process=ev("original326/stages/01-compile/process-result.json"), obs=attempt.module_budget_observations[n4.module];
  check("actual326 exact execution",H.original_execution.source_commit === attempt.source_commit && H.original_execution.base_commit === attempt.base_commit && H.original_execution.run_id === 52056347090 && H.original_execution.job_id === 160958945988 && H.original_execution.attempt === 1);
  check("failed first compile, no acceptance or spatial start",process.returncode === 1 && process.timed_out === false && Object.keys(attempt.accepted_fresh_modules).length === 0 && Object.keys(attempt.module_budget_observations).length === 1 && H.original_outcome.spatial_started === false);
  check("exact raw compile elapsed",E.get("original326/stages/01-compile/process-result.json").body.includes('"elapsed_seconds": 0.6584205209999254') && H.exact_observed_decimal_literals.compile_elapsed_seconds === "0.6584205209999254");
  check("exact raw measured CPU",E.get("original326/attempt-result.json").body.includes('"measured_child_cpu_seconds": 0.604861') && H.exact_observed_decimal_literals.module_measured_child_cpu_seconds === "0.604861");
  check("exact raw module wall",E.get("original326/attempt-result.json").body.includes('"wall_elapsed_including_stage_evidence_seconds": 1.2318235139999842') && H.exact_observed_decimal_literals.module_wall_including_stage_evidence_seconds === "1.2318235139999842");
  check("debit covers whole module rather than just process",obs.wall_elapsed_including_stage_evidence_seconds > process.elapsed_seconds && obs.wall_elapsed_including_stage_evidence_seconds < 2 && obs.measured_child_cpu_seconds < 1);
  check("aggregate wall debit conservatively covers saved attempt",attempt.aggregate_native_wall_seconds === 9.555676561000041 && attempt.aggregate_native_wall_seconds < 10 && H.exact_observed_decimal_literals.attempt_aggregate_wall_seconds === "9.555676561000041");
  check("aggregate CPU conservative bound from real counters",obs.start_child_system_seconds >= 0 && obs.start_child_user_seconds >= 0 && obs.start_child_system_seconds+obs.start_child_user_seconds+obs.measured_child_cpu_seconds < 1);
  check("remaining N4 allowances1188/1189",n4.module_limits.native_wall_seconds-R.per_module_debits[0].wall_seconds === 1188 && n4.module_limits.native_cpu_seconds-R.per_module_debits[0].cpu_seconds === 1189 && R.current_and_prior_share_original_caps === true && R.no_reset_between_stages === true);
  check("remaining aggregate allowances1790/1799",S.limits.overall_wall_seconds-R.aggregate_debit.wall_seconds === 1790 && S.limits.overall_cpu_seconds-R.aggregate_debit.cpu_seconds === 1799);
  check("historical spatial -9 stays qualified",ev("spatial_historical_repair_packet").original_failure.includes("exit -9 after 28.735116752002796 seconds") && H.prior_spatial_failure.exit_code === -9 && H.prior_spatial_failure.elapsed_seconds_literal === "28.735116752002796" && H.prior_spatial_failure.cause === "UNKNOWN" && H.prior_spatial_failure.local_owner_charge_reset === false);
  check("zero326 spatial debit not zero lifetime claim",H.prior_spatial_failure.original326_debit_is_not_a_zero_lifetime_cost_claim === true && R.earlier_spatial_minus_nine_charge_reset === false);
  check("partial failed ilean supplies no acceptance",H.original_outcome.partial_ilean_is_acceptance === false && ev("original326/n4-ilean-original.json").status === "FAILED_OR_PARTIAL_COMPILER_OUTPUT" && Object.keys(attempt.auxiliary_compiler_outputs).length === 0);
  check("CG135 exact repaired source",ev("repair_peer135_index").selected_repair_source === n4.git_blob && H.repair_peer.git_blob === "c246558a328032b98427304792271224d864f6f5");
  check("genuine owner358 source-only review",ev("owner358_repair_review").status === "PASS_EXACT_SOURCE_REPAIR_UNCOMPILED" && H.owner358_review.git_blob === "b254500182407e44ec2f0a4f056ee9dbe61310d2");
  const external=ev("external295_summary"), whole=E.get("external295_whole");
  check("genuine focused295 source-only review",external.status === "PASS_SOURCE_ONLY_UNCOMPILED" && external.reproduction.checks === 155 && external.scope.activation_authorized === false && eq(external.packet,pin(whole.record)));
  check("focused295 selected source and audit literal",eq(external.selected_source,pin(F.get(n4.source.path).record)) && eq(external.unchanged_audit,pin(F.get(n4.audit.path).record)));
  check("repair still native pending",H.selected_source_native_acceptance === null && A.current_native_acceptance === null && n4.source_native_acceptance === null);
  check("six114 component first unchanged",H.six_source_component_first.index === "21d1757076de0dc7b06cf3dc4b533fb2e2a88b93" && eq(H.six_source_component_first.counts,[6,8,114,18]) && H.six_source_component_first.unchanged === true && K.carrier_plan.six_source_component_changed === false);
  check("future identities still NULL",["future_carrier","future_base","future_source","future_run","future_job"].every(k => H[k] === null));
  check("no component provider or host",H.provider_requests === 0 && H.host_authored === false && bind.provider_requests_by_component === 0 && !C.includes("urllib.request") && !C.includes("requests.get"));
  check("no old suite rerun or runtime execution",eq(input.inherited_checks_executed,[]) && input.Python_executed === false && input.Python_AST_executed === false && input.Lean_executed === false && input.native_actions === 0 && input.provider_requests === 0 && input.ref_mutations === 0 && input.workflow_actions === 0);
  return {
    schema:"p196-n4-spatial-retry-focused-author-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE_RETRY",
    checks_passed:checks.length,checks_failed:0,checks,
    selected:input.files.map(f=>({path:f.path,record:f.record})),
    scope:{modules:2,endpoints:2,arguments:16,stages:6,parent_objects:25,parent_files:60,final_objects:27,final_files:66},
    inverse:input.inverse.counts,prior_debits:R,old_suites_reexecuted:[],
    Python_executed:false,Python_AST_executed:false,Lean_executed:false,native_actions:0,provider_requests:0,ref_mutations:0
  };
}
