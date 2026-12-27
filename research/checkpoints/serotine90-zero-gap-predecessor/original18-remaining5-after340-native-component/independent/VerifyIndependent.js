"use strict";

/* Source/data review only. This verifier never evaluates Python or Lean and
   does not repeat the accepted original340 or historical proof/native suites. */
function verifyRemainingFiveAfter340Independent(input, U) {
  const checks = [];
  function check(name, ok) {
    if (!ok) throw new Error("remaining5 independent: " + name);
    checks.push({name, status:"PASS"});
  }
  const equal = (a,b) => U.equalLosslessValues(a,b);
  const keys = x => Object.keys(x).sort();
  const pin = r => {
    if (!r || typeof r !== "object") throw new Error("Missing record");
    const n = r.bytes === undefined ? r.size : r.bytes;
    if (!Number.isSafeInteger(n) || n < 0 ||
        (r.bytes !== undefined && r.size !== undefined && r.bytes !== r.size))
      throw new Error("Conflicting or unsafe byte count");
    const g = r.git_blob || r.computed_git_blob;
    if (r.git_blob && r.computed_git_blob && r.git_blob !== r.computed_git_blob)
      throw new Error("Conflicting Git aliases");
    return {bytes:n,sha256:r.sha256,git_blob:g};
  };
  function identity(name, item) {
    const got = U.rawIdentity(U.utf8Encode(item.body,U.LIMITS.logical_record_bytes));
    check(name, equal(pin(got),pin(item.record)));
  }
  const occurrences = (text, part) => text.split(part).length-1;
  const lossless = raw => U.parseLosslessJSON(raw).value;
  const numberSource = value => typeof value === "number" ? String(value) : value.source;
  const project = rows => Object.fromEntries(Object.entries(rows).map(([k,v])=>[k,pin(v)]));
  function method(text,name) {
    const cls=/^class Original(?:RemainingFive|Six)\(/m.exec(text);
    if(cls) text=text.slice(cls.index);
    const needle="    def "+name+"(";
    const start=text.indexOf(needle);
    if(start<0)throw new Error("Missing method "+name);
    const rest=text.slice(start+needle.length);
    const next=rest.search(/\n(?:    def |def main\()/);
    return text.slice(start,next<0?text.length:start+needle.length+next+1);
  }
  function topFunction(text,name) {
    const start=text.indexOf("def "+name+"(");
    if(start<0)throw new Error("Missing function "+name);
    const rest=text.slice(start+1);
    const next=rest.search(/\n(?:def |class |g = |a = |PREFIX340_HELPER)/);
    return text.slice(start,next<0?text.length:start+1+next+1);
  }
  const hasAll = (text,parts) => parts.every(p=>text.includes(p));
  const printNames = text => [...text.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
  const imports = text => [...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const qualify = (name,module) => name.includes(".") ? name : module+"."+name;
  function decimalCeiling(text) {
    if(!/^\d+(?:\.\d+)?$/.test(text))throw new Error("Unexpected positive decimal");
    const [a,b=""]=text.split(".");
    return Number(BigInt(a)+(b&&/[1-9]/.test(b)?1n:0n));
  }
  function sumIntegerDecimal(n,text) {
    const [a,b=""]=text.split(".");
    return String(BigInt(a)+BigInt(n))+(b?"."+b:"");
  }

  check("input purpose is inactive component source review",
    input.schema==="p196-remaining5-after340-independent-complete-input-v1" &&
    input.purpose==="SOURCE_ONLY_COMPONENT_DELTA_REVIEW_NO_NATIVE_OR_OLD_SUITE_EXECUTION");
  for(const name of ["index","input","verifier","expected_checks"])
    identity("author complete "+name,input.author[name]);
  const A=JSON.parse(input.author.input.body), F=A.files;
  identity("byte utility",A.utility);
  check("selected author input is complete",Object.keys(F).length===15);
  for(const [name,item] of Object.entries(F))identity("author input member "+name,item);
  for(const [git,item] of Object.entries(input.supplemental)) {
    identity("supplemental "+git,item);
    check("supplemental key "+git,pin(item.record).git_blob===git);
  }
  const X=JSON.parse(F.inverse.body), S=JSON.parse(F.scope_after.body),
        B=JSON.parse(F.scope_before.body), N=JSON.parse(F.inactive_after.body),
        BN=JSON.parse(F.inactive_before.body), C=F.controller_after.body,
        BC=F.controller_before.body, H=F.prefix_helper_added.body;
  const IX=JSON.parse(input.author.index.body);
  const extra=git=>{
    const item=input.supplemental[git];
    if(!item)throw new Error("Missing supplemental "+git);
    return item.body;
  };
  const G=extra("c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  const AH=extra("407d221861526c044ae7d059f8260a55a9e252fb");
  const AM=JSON.parse(extra("246e23132c769c7be2b167f93e0d6a1d95a8d810"));
  const authorResult=JSON.parse(input.author.expected_checks.body);
  check("author194 was reproduced exactly once and remains literal",
    input.author.observed_reproduction.executions_by_this_reviewer===1 &&
    input.author.observed_reproduction.old_native_or_proof_suite_executions===0 &&
    input.author.observed_reproduction.body===input.author.expected_checks.body &&
    authorResult.checks_passed===194);
  check("no author or accepted suite is invoked by independent verifier",
    input.disclosure.actual340_review_reexecuted===false &&
    input.disclosure.source_repair_42_reexecuted===false &&
    input.disclosure.retained_supplier_proof_suites_reexecuted===false &&
    input.disclosure.python_or_lean_execution===false);
  check("prior authorship disclosed",
    input.disclosure.authored_current_remaining5_changes===false &&
    input.disclosure.prior_authorship.includes("scoped original340") &&
    input.disclosure.prior_authorship.includes("plumbing"));

  const selected={controller:"e0e2726211c0956b150783fb0be7c4f4be921af5",
    scope:"0443ff1f0d43c83211cfbd82ba036d055be08e51",
    prefix_helper:"b1c0a13401cd131a495f0d29c31db9508270fd57",
    inactive:"3918ba89e917eeafbf0e5444144eea131fa3d4ff"};
  const roles={controller:"controller_after",scope:"scope_after",
    prefix_helper:"prefix_helper_added",inactive:"inactive_after"};
  for(const [role,git] of Object.entries(selected))
    check("selected "+role,equal(pin(IX.selected[role]),pin(F[roles[role]].record)) &&
      pin(F[roles[role]].record).git_blob===git);
  for(const [key,item] of Object.entries(X.files))
    check("whole inverse literal "+key, F[key].body===item.body &&
      equal(pin(F[key].record),pin(item.record)));
  check("complete inverse has seven endpoint bodies",Object.keys(X.files).length===7);
  let forward=F.controller_before.body;
  for(const [i,e] of X.controller_ordered_edits.entries()) {
    check("forward positioned controller span "+i,
      Number.isSafeInteger(e.offset)&&e.offset>=0&&forward.slice(e.offset,e.offset+e.before.length)===e.before);
    forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);
  }
  check("forty spans reconstruct complete selected controller",
    X.controller_ordered_edits.length===40&&forward===C);
  let backward=C;
  for(const [i,e] of [...X.controller_ordered_edits].reverse().entries()) {
    check("inverse positioned controller span "+i,
      backward.slice(e.offset,e.offset+e.after.length)===e.after);
    backward=backward.slice(0,e.offset)+e.before+backward.slice(e.offset+e.after.length);
  }
  check("complete baseline controller restored",backward===BC);
  check("scope and inactive inverse retain full before/after bodies",
    X.scope_inversion.includes("complete scope_after")&&
    X.inactive_inversion.includes("complete inactive_after")&&
    F.scope_before.body!==F.scope_after.body&&F.inactive_before.body!==F.inactive_after.body);
  check("new helper is an exact reversible creation",X.new_helper_inversion.includes("Remove the added prefix helper"));
  const repair=X.prefix_identity_schema_repair;
  check("pre-review identity-projection repair is exactly reconstructible",
    occurrences(H,repair.after)===1&&
    H.replace(repair.after,repair.before)===extra(repair.previous)&&
    repair.current===selected.prefix_helper);
  check("new pin handles actual size records and rejects conflicting byte counts",
    hasAll(H,['size = r["bytes"] if "bytes" in r else r["size"]',
      'if type(size) is not int or size < 0:',
      'if "bytes" in r and "size" in r and r["bytes"] != r["size"]:']));
  check("helper name cannot be shadowed by parent-contract local p",
    C.includes('prefix340 = local_module("p196_remaining5_accepted340"')&&
    C.includes("prefix340.validate(g, self, HERE")&&C.includes("prefix340.restore(g, self, HERE")&&
    !/\bp\.(?:validate|restore)\(/.test(C));

  const expectedCounts={fresh_modules:5,new_full_endpoints:7,explicit_arguments:96,
    source_compiles:5,same_object_replays:5,full_audit_files:5,native_stages:15,
    retained_base_parent_objects:25,retained_base_parent_context_files:60,
    additional_existing_objects:4,additional_existing_context_files:14,
    retained_parent_objects:29,retained_parent_context_files:74,new_fixed_source_audit_files:10,
    initial_context_files:84,final_context_objects:34,final_context_files:89,
    accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,
    infrastructure_compiles:0,canonical_ledger_entries_added:0};
  check("exact5/7/96/15 counts",equal(S.counts,expectedCounts)&&equal(IX.scope,expectedCounts));
  check("accepted340 first target removed from native target list",
    S.targets.length===5&&equal(S.targets.map(t=>t.module),B.targets.slice(1).map(t=>t.module))&&
    S.accepted340.module===B.targets[0].module&&
    !S.targets.some(t=>t.module===S.accepted340.module));
  check("retained first full18 source/audit/header remains literal",
    equal(S.accepted340.retained_target,B.targets[0]));
  const oldNext=extra("d1f140f1034e85047d3d9d053500c12c9b85b035"),
        newNext=extra("e3837a5299663c371103f6357341724c203c3f27");
  const option="set_option maxHeartbeats 2000000 in\n";
  check("only NextCell finite scoped heartbeat insertion",
    occurrences(newNext,option)===1&&newNext.replace(option,"")===oldNext&&
    newNext.includes(option+"theorem original88_retained_donor_next_cell_of_first_bit_zero"));
  check("NextCell public full18 and complete audit remain exact",
    equal(S.targets[0].full_statements,B.targets[1].full_statements)&&
    equal(S.targets[0].audit,B.targets[1].audit));
  check("four later complete target records remain literal",
    S.targets.slice(1).every((t,i)=>equal(t,B.targets[i+2])));
  check("scope never uses stale NextCell identity",!F.scope_after.body.includes("d1f140f1034e85047d3d9d053500c12c9b85b035"));
  check("immutable runtime limits and allowed axioms",equal(S.runtime,B.runtime)&&
    equal(S.limits,B.limits)&&equal(S.allowed_axioms,B.allowed_axioms)&&equal([...S.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"])&&
    S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.one_cpu===true&&
    S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3);
  check("compact authentication/materialization class is literal",
    C.slice(C.indexOf("class CompactInput:"),C.indexOf("class OriginalRemainingFive"))===
    BC.slice(BC.indexOf("class CompactInput:"),BC.indexOf("class OriginalSix")));
  for(const name of ["require","local_module","pin","valid_pin","sha_record","exact_paths"])
    check("unchanged top-level helper "+name,topFunction(C,name)===topFunction(BC,name));
  for(const name of ["validate_parent_receipt","stage","observed_compiler","export"])
    check("unchanged native/parent method "+name,method(C,name)===method(BC,name));
  check("three original engine/exporter/runtime helpers are literal",
    equal(S.helpers.slice(0,3),B.helpers.slice(0,3)));
  check("old accepted28 supplier helper and manifest are literal",
    equal(S.accepted_suppliers_helper,B.accepted_suppliers_helper)&&
    equal(S.accepted_suppliers_manifest,B.accepted_suppliers_manifest)&&
    equal(S.merged_parent_context,B.merged_parent_context)&&equal(S.merged_parent_objects,B.merged_parent_objects));
  check("literal supplier helper validates its own28/71 contract independently",
    hasAll(AH,['len(gate.objects) == 28 and len(merged) == 71',
      'manifest["merged_parent_context"]','manifest["merged_parent_objects"]'])&&
    !AH.includes('["retained_parent_objects"]')&&!AH.includes('["retained_parent_context_files"]'));
  check("base25 and existing three suppliers close to28/71",
    keys(AM.base_parent_objects).length===25&&keys(AM.base_parent_context).length===60&&
    keys(AM.merged_parent_objects).length===28&&keys(AM.merged_parent_context).length===71&&
    equal(AM.merged_parent_objects,S.merged_parent_objects)&&equal(AM.merged_parent_context,S.merged_parent_context));
  check("all sixteen separately accepted supplier inputs are unchanged",
    AM.files.length===16&&AM.files.every(r=>S.fixed_input_files.some(v=>v.path===r.path&&equal(pin(v.record),pin(r.record)))));

  const prior=lossless(F.attempt.body), root=JSON.parse(F.root.body), peer=JSON.parse(F.peer.body),
    comp=lossless(F.compile.body), replay=lossless(F.replay.body), audit=lossless(F.audit.body),
    failed=lossless(F.failed_process.body), T=S.accepted340.retained_target;
  check("exact original340 scoped Root and peer authority",
    root.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"&&
    peer.status==="PASS_SCOPED_ONE_MODULE_FULL18_NATIVE_ORIGINAL_REVIEW"&&
    root.independent_review===pin(F.peer.record).git_blob&&
    equal(root.execution,S.accepted340.execution)&&equal(peer.execution,root.execution)&&
    root.remaining_five_accepted===false&&root.full_six_accepted===false);
  check("Root accepted source/audit/object/full18 join",
    equal(pin(root.source),pin(T.source))&&equal(pin(root.audit),pin(T.audit))&&
    equal(pin(root.object),S.accepted340.object)&&equal(root.full_statement,T.full_statements[0]));
  check("independent original34080 is reused without re-execution",
    peer.reproducibility.checks_passed===80&&input.disclosure.actual340_review_reexecuted===false);
  check("whole340 failed batch and last04 remain unaccepted",
    prior.status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"&&prior.last_started_stage==="04-compile"&&
    equal(keys(prior.accepted_fresh_modules),[S.accepted340.module])&&
    prior.completed_stage_records.length===4&&failed.returncode===1&&failed.status==="FAILED"&&
    failed.timed_out===false&&failed.raw_streams_complete===true);
  check("recorded native triple source/object/full header is unchanged",
    equal(prior.accepted_fresh_modules[S.accepted340.module].full_statements,T.full_statements)&&
    equal(pin(prior.accepted_fresh_modules[S.accepted340.module].object),S.accepted340.object));
  for(const [i,k] of ["compile","replay","audit"].entries()) {
    const r=lossless(F[k].body), ref=prior.completed_stage_records[i];
    check("scoped original triple reference "+k,
      ref.name===String(i+1).padStart(2,"0")+"-"+k&&ref.status==="PASS"&&
      equal(pin(ref.record),pin(F[k].record))&&r.module===S.accepted340.module&&
      r.status==="PASS"&&r.process.returncode===0&&
      equal(pin(r.context_after[T.context_object]),S.accepted340.object));
  }
  check("replay and audit keep the exact lossless fingerprint epoch",
    equal(comp.context_after,replay.context_before)&&equal(replay.context_before,replay.context_after)&&
    equal(replay.context_after,audit.context_before)&&equal(audit.context_before,audit.context_after));
  const retained=Object.fromEntries(Object.keys(S.accepted340.restored_context).map(p=>[p,audit.context_after[p]]));
  check("actual29/74 restored byte projection matches genuine340 context",
    keys(retained).length===74&&equal(project(retained),S.accepted340.restored_context));
  const excluded=Object.keys(audit.context_after).filter(p=>!(p in retained)).sort();
  check("only ten remaining source/audit inputs removed from historical84",
    equal(excluded,S.targets.flatMap(t=>[t.context_source,t.context_audit]).sort())&&
    Object.keys(audit.context_after).length===84);
  check("only three accepted first-module files extend28/71",
    equal(keys(S.accepted340.restored_context).filter(p=>!(p in S.merged_parent_context)).sort(),
      [T.context_source,T.context_audit,T.context_object].sort())&&
    Object.entries(S.merged_parent_context).every(([p,v])=>equal(v,S.accepted340.restored_context[p]))&&
    keys(S.accepted340.restored_objects).length===29&&
    Object.entries(S.merged_parent_objects).every(([m,v])=>equal(v,S.accepted340.restored_objects[m])));
  check("Root absence qualifications remain intact",
    root.mandatory_missing_or_unclaimed_facts.some(v=>v.includes("after-native compiler"))&&
    root.mandatory_missing_or_unclaimed_facts.some(v=>v.includes("artifact-only")));
  check("large original fingerprint integers retain their lexemes",
    Object.values(audit.context_after).some(r=>typeof r.mtime_ns==="object"&&
      /^\d{16,}$/.test(r.mtime_ns.source)));

  const cost=prior.retry_cumulative_costs, debit=S.retry_budget.aggregate_debit;
  check("exact genuine cumulative cost lexemes",
    numberSource(cost.current_attempt_wall_seconds)==="144.072965109"&&
    numberSource(cost.current_measured_child_cpu_seconds)==="125.831761"&&
    numberSource(cost.cumulative_charged_wall_seconds)==="220.072965109"&&
    numberSource(cost.cumulative_charged_cpu_seconds)==="201.831761"&&
    numberSource(failed.elapsed_seconds)==="72.53581813300002");
  check("original329 charge is included once in actual340 cumulative cost",
    equal(cost.conservative_prior_debit,{cpu_seconds:76,wall_seconds:76})&&
    sumIntegerDecimal(76,numberSource(cost.current_attempt_wall_seconds))===
      numberSource(cost.cumulative_charged_wall_seconds)&&
    sumIntegerDecimal(76,numberSource(cost.current_measured_child_cpu_seconds))===
      numberSource(cost.cumulative_charged_cpu_seconds)&&
    cost.prior_completed_child_cpu_seconds===null&&cost.prior_debit_is_measurement===false);
  check("ceilings221wall202CPU preserve all earlier cost",
    debit.wall_seconds===decimalCeiling(numberSource(cost.cumulative_charged_wall_seconds))&&
    debit.cpu_seconds===decimalCeiling(numberSource(cost.cumulative_charged_cpu_seconds))&&
    equal(debit,{wall_seconds:221,cpu_seconds:202})&&
    S.retry_budget.original329_doublecounted===false&&S.retry_budget.accepted_prefix_cost_refunded===false);
  check("original329 full history remains literal",
    equal(S.original329_history,B.retry_history)&&equal(S.original329_budget,B.retry_budget));
  check("1200 group ceiling with original1800 record is unchanged",
    equal(S.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&
    equal(S.retry_budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800}));
  check("remaining subtracts prior once without per-stage reset",
    hasAll(method(C,"remaining"),['wall, cpu = super().remaining()',
      'group["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',
      'group["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',
      'wall -= debit["wall_seconds"]','cpu -= debit["cpu_seconds"]'])&&
    occurrences(method(C,"remaining"),'wall -= debit["wall_seconds"]')===1);
  check("new helper preserves JSON decimal and integer originals",
    H.includes("json.loads(raw, parse_float=Decimal)")&&H.includes("rounding=ROUND_CEILING")&&
    H.includes('g.write_new(gate.evidence / "original340"'));
  check("source validation precedes restoration and native calls",
    method(C,"prepare").indexOf("self.validate_prior_cost()")<
      method(C,"prepare").indexOf("a.restore(")&&
    method(C,"prepare").indexOf("a.restore(")<method(C,"prepare").indexOf("prefix340.restore(")&&
    method(C,"prepare").indexOf("prefix340.restore(")<method(C,"prepare").indexOf('for row in s["targets"]'));
  check("source-only helper contains no native or provider operation",
    !/\b(?:subprocess|urlopen|requests|Popen|os\.system)\b/.test(H)&&
    !/\b(?:eval|exec|compile)\s*\(/.test(H));
  const gMethods=new Set([...G.matchAll(/^\s*def (\w+)\(/gm)].map(m=>m[1]));
  const invoked=[...new Set([...H.matchAll(/\bg\.(\w+)\(/g)].map(m=>m[1]))].sort();
  check("all new helper engine calls resolve to literal engine methods",invoked.every(m=>gMethods.has(m)));
  check("future object materialization must be host-bound and physically rehashed",
    hasAll(H,['observed["state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER"',
      'observed["current_source_commit"] == gate.binding["source_commit"]',
      'root.is_relative_to(temporary) and not root.is_relative_to(gate.context)',
      'body = g.read_pinned(root, relative, contract["object"]',
      'contract["object"]["bytes"], gate.protected_inputs)',
      'gate.protected_unchanged(full=True)']));
  check("restoration cannot replace an accepted file or object",
    hasAll(H,['module not in gate.objects','all(m in gate.objects for m in target["imports"])',
      'path not in old_context','all(current[p] == rec for p, rec in old_context.items())',
      'all(gate.objects[m] == rec for m, rec in old_objects.items())']));
  check("restoration creates a new epoch without relabelling the old one",
    hasAll(H,['"historical_epoch_relabelled": False','"accepted_prefix_compiles": 0',
      '"accepted_prefix_replays": 0','"accepted_prefix_audits": 0',
      '"canonical_ledger_entries_added": 0','"new_mathematical_credit": 0']));

  let endpointTotal=0,argTotal=0;
  const available=new Set(keys(S.accepted340.restored_objects));
  for(const [i,t] of S.targets.entries()) {
    const src=extra(t.source.git_blob), aud=extra(t.audit.git_blob), old=B.targets[i+1];
    check("target source/audit byte pins "+i,
      equal(pin(t.source),pin(input.supplemental[t.source.git_blob].record))&&
      equal(pin(t.audit),pin(input.supplemental[t.audit.git_blob].record)));
    check("target direct imports and native topological order "+i,
      equal(imports(src),t.imports)&&t.imports.every(m=>available.has(m))&&!available.has(t.module));
    check("target declared namespace "+i,occurrences(src,"\nnamespace "+t.module+"\n")===1);
    check("target source query endpoints "+i,
      equal(printNames(src).map(n=>qualify(n,t.module)),t.source_axiom_endpoints)&&
      equal(t.source_axiom_endpoints,t.endpoints));
    check("target audit query multiplicities "+i,
      equal(printNames(aud).map(n=>qualify(n,t.module)),t.audit_print_occurrences.flatMap(r=>Array(r.count).fill(r.endpoint))));
    check("target full-statement retention "+i,equal(t.full_statements,old.full_statements));
    if(t.original_audit_file)
      check("literal full audit plus exact print suffix "+i,
        aud===extra(t.original_audit_file.git_blob)+t.execution_audit_append_only_suffix);
    else
      check("complete original audit unchanged "+i,
        equal(pin(t.audit),pin(t.original_audit))&&t.execution_audit_append_only_suffix==="");
    for(const [j,f] of t.full_statements.entries()) {
      check("full source/header/audit call "+i+"/"+j,
        occurrences(src,f.public_header+" := by")===1&&
        occurrences(aud,f.full_header+f.header_delimiter)===1&&
        occurrences(aud,f.full_call)===1);
      const words=f.full_call.trim().split(/\s+/),leaf=f.endpoint.split(".").pop();
      check("all explicit caller arguments in order "+i+"/"+j,
        words[0]==="exact"&&[f.endpoint,leaf].includes(words[1])&&
        equal(words.slice(2),f.argument_names)&&f.argument_names.length===f.explicit_arguments);
      endpointTotal++;argTotal+=f.explicit_arguments;
    }
    available.add(t.module);
  }
  check("five full audits contain all seven endpoints and96 arguments",
    endpointTotal===7&&argTotal===96&&available.size===34);
  check("zero-argument certificate is preserved explicitly",
    S.targets[2].full_statements[0].explicit_arguments===0&&
    S.targets[2].full_statements[0].argument_names.length===0);
  const graph=S.dependency_closure, seen=new Set(["Std"]);
  check("all34 declared source nodes unique",graph.length===34&&new Set(graph.map(r=>r.module)).size===34);
  for(const node of graph){
    check("declared source DAG "+node.module,node.imports.every(m=>seen.has(m)));
    seen.add(node.module);
  }
  check("source DAG import edge count49",
    graph.reduce((n,r)=>n+r.imports.filter(m=>m!=="Std").length,0)===49);
  check("authoritative restored29 plus new5 equals complete source DAG",
    equal([...available].sort(),graph.map(r=>r.module).sort()));
  check("historical SixthOne pending marker is isolated and disclosed",
    graph.find(r=>r.module===S.accepted340.module).status==="NEW_SOURCE_NATIVE_PENDING"&&
    graph.find(r=>r.module===S.accepted340.module).object===null&&
    !C.includes('["dependency_closure"]')&&input.disclosure.metadata_qualification.includes("historical"));

  check("Fifteen adapter remains exact and module scoped",
    equal(S.duplicate_audit_observation,B.duplicate_audit_observation)&&
    S.duplicate_audit_observation.module===S.targets[1].module&&
    method(C,"stage").includes('if kind != "audit" or row["module"] != duplicate["module"]:')&&
    method(C,"stage").includes('found[0][2] == found[1][2]')&&
    method(C,"stage").includes("finally:\n            g.observed_axioms = original_parser"));
  check("Fifteen now executes as stage06 without hardcoded old09",
    S.targets.indexOf(S.targets.find(t=>t.module===S.duplicate_audit_observation.module))===1&&
    !method(C,"stage").includes("09-audit")&&!method(C,"stage").includes("number == 9"));
  check("only five compile/replay/audit triples are queued",
    hasAll(method(C,"run"),['for row in self.scope["targets"]:',
      'for kind in ("compile", "replay", "audit"):','self.stage(number, kind, row, "NEW_SOURCE")'])&&
    occurrences(method(C,"run"),"self.stage(")===1);
  check("acceptance requires complete triples with source/audit axiom equality",
    hasAll(method(C,"run"),['observations["compile"] == observations["audit"]',
      'len(self.accepted) == 5','len(self.objects) == 34','len(final) == 89',
      'len(self.stage_records) == 15','all(r["status"] == "PASS" for r in self.stage_records)']));
  check("both exact R95 compiler observations and final budget are mandatory",
    method(C,"run").includes('self.observed_compiler("before-native")')&&
    method(C,"run").includes('self.observed_compiler("after-native")')&&
    method(C,"run").lastIndexOf("self.remaining()")<
      method(C,"run").indexOf('self.status = "FIVE_REMAINING_MODULES_SEVEN_FULL_ENDPOINTS96_ACCEPTED"'));
  check("current complete parent epoch remains protected",
    hasAll(method(C,"run"),['all(self.objects[m] == old for m, old in self.parent_objects.items())',
      'all(final[p] == old for p, old in self.parent_snapshot.items())',
      'all(final[p] == old for p, old in self.base_parent_snapshot.items())']));
  check("failed attempts preserve partial evidence without full acceptance",
    hasAll(method(C,"close_receipt"),['"FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"',
      '"partial_object_presence_is_not_acceptance": True','"accepted_fresh_modules": self.accepted',
      '"retry_cumulative_costs": self.retry_cost_record()'])&&
    method(C,"run").includes('finally:\n                    self.export("stage", name)'));
  check("native acceptance preserves zero ledger/provider/prefix counts",
    hasAll(method(C,"run"),['"retained_prefix_recompilations": 0',
      '"retained_prefix_replays": 0','"retained_prefix_audit_reruns": 0',
      '"canonical_replay_key": None','"canonical_ledger_written": False',
      '"provider_requests_by_component": 0','"trace_synthesized": False']));
  check("future current execution/object location and authority stay NULL",
    ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review"]
      .every(k=>N[k]===null)&&Object.entries(N.accepted340_object).every(([k,v])=>k==="state"||v===null)&&
    S.accepted340.current_carrier===null&&S.accepted340.current_object_location===null&&
    S.future_compact_authority===null&&S.future_current_execution===null);
  check("inactive template cannot satisfy active component state",
    N.state.startsWith("INACTIVE_")&&!C.includes('binding["state"] == "'+N.state+'"'));
  check("future executable binding carries correct selected pins and historical317",
    equal(pin(N.controller_record),pin(F.controller_after.record))&&
    equal(pin(N.scope_record),pin(F.scope_after.record))&&equal(N.parent,S.admitted_parent));
  check("current host execution identity is explicitly checked",
    hasAll(C,['os.environ.get("GITHUB_SHA") == binding["source_commit"]',
      'os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])',
      'type(binding["job_id"]) is int and binding["job_id"] > 0',
      'os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]',
      'os.environ.get("GITHUB_JOB") == binding["job_name"]']));

  const runtimeRows=[{path:"original18_remaining5_after340.py",record:F.controller_after.record},
    {path:"scope.json",record:F.scope_after.record},{path:"run-binding.inactive.json",record:F.inactive_after.record},
    ...S.helpers,...S.fixed_input_files];
  check("runtime path count49 and fixed input count41",
    runtimeRows.length===49&&S.fixed_input_files.length===41&&new Set(runtimeRows.map(r=>r.path)).size===49);
  check("all runtime paths are safe relative paths",
    runtimeRows.every(r=>r.path&&!r.path.startsWith("/")&&!r.path.includes("\\")&&
      r.path.split("/").every(p=>p&&p!=="."&&p!=="..")));
  check("all55 publication rows including self are explicit and unique",
    IX.publication.length===54&&IX.publication_files_including_index===55&&
    new Set(IX.publication.map(r=>r.path).concat(IX.self_publication_path)).size===55);
  const pubMap=new Map(IX.publication.map(r=>[r.path,r]));
  for(const row of runtimeRows){
    const p=pubMap.get(IX.directory+"/"+row.path);
    check("published runtime binding "+row.path,p&&equal(pin(p),pin(row.record)));
  }
  check("all selected runtime sources are represented by immutable complete records",
    IX.runtime_file_count===49&&
    equal(pin(IX.complete_inverse),pin(F.inverse.record))&&
    equal(pin(IX.source_input),pin(input.author.input.record))&&
    equal(pin(IX.source_checks),pin(input.author.expected_checks.record)));
  check("no current run/activation/native result is claimed",
    input.disclosure.provider_log_archive_requests===0&&input.disclosure.ref_or_activation_actions===0&&
    input.disclosure.future_current_carrier===null&&input.disclosure.future_current_execution===null);

  return {schema:"p196-remaining5-after340-independent-source-checks-v1",
    status:"PASS_SOURCE_ONLY_REMAINING5_COMPONENT",
    checks_passed:checks.length,checks,
    selected,scope:expectedCounts,
    author194_reproduction:"EXACT_ONCE_RECORDED_NO_SECOND_EXECUTION",
    accepted340_review80:"REUSED_WITH_PRIOR_AUTHORSHIP_DISCLOSED_NOT_REEXECUTED",
    unchanged_supplier_native_suites:0,source_proof_reproofs:0,python_execution:false,lean_execution:false,
    source_corrections_required:[],
    metadata_qualification:input.disclosure.metadata_qualification,
    prerequisite:"Future host must authenticate the complete current carrier and bind the exact accepted340 object member before this component can restore it.",
    future_current_carrier:null,future_current_execution:null,provider_actions:0,ref_actions:0};
}
