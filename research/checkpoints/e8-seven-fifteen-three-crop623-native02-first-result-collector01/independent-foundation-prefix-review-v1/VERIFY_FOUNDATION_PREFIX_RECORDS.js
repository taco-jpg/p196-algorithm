function verifyFoundationGatePrefix(E, index, hashText) {
  "use strict";
  const checks = [], failures = [], P = {}, pins = {};
  const canon = x => Array.isArray(x) ? x.map(canon) : x && typeof x === "object"
    ? Object.fromEntries(Object.keys(x).sort().map(k => [k, canon(x[k])])) : x;
  const eq = (a,b) => JSON.stringify(canon(a)) === JSON.stringify(canon(b));
  const test = (id, ok, detail) => {
    const row = {check:id, result:ok ? "PASS" : "FAIL", detail};
    checks.push(row); if (!ok) failures.push(row);
  };
  const need = ["master","target","failed_target","strict","replay","audit",
    "failed_strict","strict_log","replay_log","audit_log","failed_strict_log",
    "audit_source","source","source_plan","source_api","source_admission",
    "source_repair_genuine","dependencies","input_map","input_receipt","input_plan",
    "input_admission","gate_source","gate_utility","runtime_install","context",
    "wrapper_plan","target_summary","artifacts","publication"];
  if (!index || !Array.isArray(index.records)) throw Error("Complete evidence index required");
  const roles = index.records.map(r => r.role);
  if (new Set(roles).size !== roles.length) throw Error("Duplicate evidence role");
  for (const role of need) if (!roles.includes(role)) throw Error("Missing role: "+role);
  for (const r of index.records) {
    if (typeof E[r.role] !== "string") throw Error("Missing full text: "+r.role);
    const actual = hashText(E[r.role]); pins[r.role] = actual;
    test("identity."+r.role, eq(actual,r.pin), {expected:r.pin,actual});
    P[r.role] = r.kind === "json" ? JSON.parse(E[r.role]) : E[r.role];
  }
  const order = [
    "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
    "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
    "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"
  ];
  const mod=order[0], failed=order[1], blocked=order[2];
  const ep="NeutralNineCap.EightBulkSevenEightPrefixExclusion.returning_phase_eight_seven_eight_eighteen_pair_impossible";
  const sourcePin={git_blob:"f8af73c3e8079e9598df54c3ebe30c6f68d07569",
    sha256:"1996f301272a2c2bef3dae33f6b42d01f64b3acaacdce8430da212f3f07853dd",bytes:15062};
  const planPin={git_blob:"d351e0f9323d64cc46cc66223d18b39f62a955a4",
    sha256:"7e9c20ea508d23b54b1eb687592307982a789cbc3b1284d310b04b3d0a483274",bytes:338273};
  const mapPin={git_blob:"7381d875a11e393d1f8d9784acedc30916167d6c",
    sha256:"958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",bytes:1815228};
  const receiptPin={git_blob:"465929d999faebe01931b4ca1d3a54c60d921a82",
    sha256:"2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",bytes:588971};
  const inputPlanPin={git_blob:"e8eb5bd406704b32bcbdd7e6d86b4d3a2c20f5d7",
    sha256:"d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09",bytes:3671};
  const m=P.master,t=P.target,ft=P.failed_target,sp=P.source_plan,wp=P.wrapper_plan;
  const map=P.input_map,ir=P.input_receipt,d=P.dependencies,api=P.source_api.targets[0];
  const ctx=P.context,rt=P.runtime_install;
  test("source.current-exact",eq(pins.source,sourcePin),pins.source);
  test("source.current-plan",eq(pins.source_plan,planPin),pins.source_plan);
  test("source.current-admission",pins.source_admission.git_blob==="014d7ef591a617a9c5aed33adc4bbf06f1b5332d"
    &&P.source_admission.status==="ROOT_ACTUAL_SOURCE_ADMITTED_FOR_FIRST_NATIVE_GATE_UNCOMPILED",pins.source_admission);
  test("source.current-api",pins.source_api.git_blob==="8daa5773856448858962260686e73e64b52c9d58"
    &&api.module===mod&&eq(api.source,sourcePin),{pin:pins.source_api,source:api.source});
  test("source.reused-source-interface-review",pins.source_repair_genuine.git_blob==="20c5cea2d37f0f5e6a390451caf340e11ca01c6d",
    pins.source_repair_genuine);
  const expectedType="theorem returning_phase_eight_seven_eight_eighteen_pair_impossible\n"
    +"    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n"
    +"    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n"
    +"    (hw : 4≤(R 0).length)\n"
    +"    (hseven : cell (fullRow k R 8) 8=7)\n"
    +"    (height : cell (fullRow k R 8) 9=8)\n"
    +"    (hfirst : cell (fullRow k R 8) 10=18)\n"
    +"    (hsecond : cell (fullRow k R 8) 11=18) : False";
  test("source.public-type",api.public_types.length===1&&api.public_types[0].header===expectedType
    &&P.source.includes(expectedType+" := by")
    &&hashText(expectedType).sha256==="71810682424a0ba2f9e45c9ee0d28e0156817a50be3658751ce3c3fe95ec17b5",api.public_types);
  for (const decl of api.declarations) {
    test("source.complete-declaration."+decl.name,
      P.source.slice(decl.start_utf16,decl.end_utf16).trimEnd()===decl.definition
      &&eq(hashText(decl.definition),decl.definition_pin),
      {start:decl.start_utf16,end:decl.end_utf16,pin:decl.definition_pin});
  }
  test("source.api-count",api.declarations.length===8&&api.public_endpoint_count===1,api.declaration_count);
  const imports=[...P.source.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  test("source.direct-imports",eq(imports,["P196.NeutralNineCap.EightBulkLocalColumns",
    "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"])&&eq(imports,sp.modules[mod].imports),imports);
  test("source.raw-lexical-guard",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(P.source),"Same raw-source predicate");
  test("cohort.exact-ordered-three",eq(sp.target_order,order)&&eq(Object.keys(sp.modules),order)
    &&eq(m.new_mathematical_targets,order),{planned:sp.target_order,master:m.new_mathematical_targets});
  test("cohort.master-remains-failed",m.status==="failed"&&m.proof_gate_status!=="passed",
    {status:m.status,proof_gate_status:m.proof_gate_status});
  test("cohort.only-foundation-completed",eq(m.completed_targets,[mod])&&eq(m.blocked_targets,[blocked])
    &&eq(Object.keys(m.targets),[mod,failed]),{completed:m.completed_targets,blocked:m.blocked_targets,targets:Object.keys(m.targets)});
  test("cohort.first-target-passed",eq(m.targets[mod],t)&&t.module===mod&&t.status==="passed"
    &&t.stage==="complete"&&eq(t.endpoints,[ep]),{status:t.status,stage:t.stage,endpoints:t.endpoints});
  test("cohort.failed-successor-explicit",eq(m.targets[failed],ft)&&ft.module===failed&&ft.status==="failed"
    &&ft.stage==="strict_compile"&&eq(ft.completed_predecessors,[mod])
    &&eq(ft.predecessor_objects,{[mod]:t.object_sha256}),ft);
  test("cohort.no-late-target-record",!Object.hasOwn(m.targets,blocked),blocked);
  test("cohort.first-no-new-predecessor",eq(t.completed_predecessors,[])&&eq(t.predecessor_objects,{}),
    {predecessors:t.completed_predecessors,objects:t.predecessor_objects});
  test("cohort.four-original-actions",eq(m.actions.map(a=>a.name),
    ["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","strict-build-1"]),m.actions.map(a=>a.name));
  test("cohort.exact-failed-original-source",ft.source_sha256===sp.modules[failed].sha256
    &&sp.modules[failed].sha256==="1bb86fd3b095a1a09da0785d5c581faf8fe2c658f6e17eb1b6e7f89de41875ea",
    {failed_source:ft.source_sha256,planned:sp.modules[failed].sha256});
  test("cohort.no-failed-replay-or-audit",!ft.replay&&!ft.endpoint_audit&&!ft.strict_object_and_replayed_object_identical,
    {replay:ft.replay??null,audit:ft.endpoint_audit??null});
  test("input.map-exact",eq(pins.input_map,mapPin)&&Object.keys(map).length===623,pins.input_map);
  test("input.receipt-exact",eq(pins.input_receipt,receiptPin)&&ir.pairs===623
    &&ir.modules_sha256===pins.input_map.sha256&&ir.source_plan_sha256===pins.input_plan.sha256,pins.input_receipt);
  test("input.plan-exact",eq(pins.input_plan,inputPlanPin),pins.input_plan);
  const inputContract={intake_receipt_sha256:receiptPin.sha256,modules_sha256:mapPin.sha256,
    pairs:623,source_plan_sha256:inputPlanPin.sha256};
  for(const [name,value] of Object.entries({source_plan:sp.native_input,master:m.native_input_contract,
      wrapper:wp.accepted_input,freeze_source_admission:P.source_admission.actual_input}))
    test("input.contract."+name,eq(value,inputContract),value);
  test("input.admission-exact",pins.input_admission.git_blob==="ce91205476bab107551fc57f711d0e2ce9f44193"
    &&eq(P.input_admission.modules,mapPin)&&eq(P.input_admission.intake_receipt,receiptPin)
    &&eq(P.input_admission.source_plan,inputPlanPin),pins.input_admission);
  test("input.no-new-target-in-map",order.every(name=>!Object.hasOwn(map,name)),order);
  test("input.full-domain",eq(Object.keys(m.verified_import_bindings).sort(),Object.keys(map).sort())
    &&m.reused_source_object_pairs===623,{record_count:Object.keys(m.verified_import_bindings).length});
  for(const [name,r] of Object.entries(map)) {
    test("input.full-record."+name,eq(r,m.verified_import_bindings[name]),
      {source_sha256:r.source_sha256,object_sha256:r.object_sha256});
    test("input.imports."+name,r.imports.every(x=>!x.startsWith("P196.")||Object.hasOwn(map,x)),r.imports);
    test("input.canonical-paths."+name,r.source==="sources/"+name.replaceAll(".","/")+".lean"
      &&r.object==="lib/"+name.replaceAll(".","/")+".olean",{source:r.source,object:r.object});
  }
  const closure=new Set(),external=new Set();
  function walk(name) {
    if(!name.startsWith("P196.")){external.add(name);return;}
    if(closure.has(name))return;
    if(!Object.hasOwn(map,name))throw Error("Missing accepted prerequisite "+name);
    closure.add(name);map[name].imports.forEach(walk);
  }
  imports.forEach(walk);
  test("dependencies.exact-101",closure.size===101&&d.original_count===100&&d.accepted_dependency_count===101
    &&eq([...closure].sort(),Object.keys(d.accepted_records).sort()),{count:closure.size,names:[...closure].sort()});
  for(const name of [...closure].sort())
    test("dependencies.full-record."+name,eq(d.accepted_records[name],map[name]),d.accepted_records[name]);
  test("dependencies.original-records",d.original622_order.length===100&&Object.keys(d.original622_records).length===100
    &&d.original622_order.every(name=>eq(d.original622_records[name],map[name])),d.original_count);
  test("dependencies.only-Crop-new",Object.keys(d.accepted_records).filter(name=>!Object.hasOwn(d.original622_records,name)).join()
    ==="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock","Exact original100 plus Crop");
  test("runtime.source-local-identity",ctx.source_commit==="9423196b6cbbf0b993e23586eb45672a9400787f"
    &&ctx.source_tree==="ea8dccf710c8b9aedb44400fbc7902183ef3a785"
    &&ctx.source_plan_sha256===pins.source_plan.sha256
    &&eq(m.native_context,ctx)&&m.native_context_sha256===pins.context.sha256
    &&m.source_plan_sha256===pins.source_plan.sha256,ctx);
  const compilerSHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";
  const checkerSHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9";
  test("runtime.pinned-official-toolchain",m.compiler_sha256===compilerSHA&&m.checker_sha256===checkerSHA
    &&rt.compiler_sha256===compilerSHA&&rt.checker_sha256===checkerSHA
    &&sp.runtime.compiler_sha256===compilerSHA&&sp.runtime.checker_sha256===checkerSHA
    &&m.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
    {compiler:m.compiler_sha256,checker:m.checker_sha256,version:m.compiler_version});
  test("runtime.checker-source",m.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"
    &&m.checker_tree==="2153faeae5e2e0fd2a8bc04bde47f0c81174dc20",
    {commit:m.checker_commit,tree:m.checker_tree});
  for(const [role,key,i] of [["strict","build",0],["replay","replay",1],["audit","endpoint_audit",2]]) {
    const a=P[role];
    test("result."+role+".original-receipt",eq(a,t[key])&&eq(a,m.actions[i]),pins[role]);
    test("result."+role+".passed",a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false
      &&a.seconds>=0&&a.seconds<1210,{status:a.status,exit:a.exit_code,timeout:a.wall_timeout,seconds:a.seconds});
    test("result."+role+".caps",eq(a.cpu_affinity,[0])&&a.cpu_limit_seconds===1200
      &&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1",
      {affinity:a.cpu_affinity,cpu:a.cpu_limit_seconds,wall:a.wall_limit_seconds,memory:a.address_space_limit_bytes,threads:a.LEAN_NUM_THREADS});
    test("result."+role+".log",a.log_sha256===pins[role+"_log"].sha256
      &&a.log.endsWith("/"+a.name+".log"),pins[role+"_log"]);
    test("result."+role+".same-payload",a.cwd===P.strict.cwd&&a.LEAN_PATH===P.strict.LEAN_PATH
      &&a.cwd.endsWith("/payload/sources")&&a.LEAN_PATH.endsWith("/payload/lib"),{cwd:a.cwd,LEAN_PATH:a.LEAN_PATH});
  }
  test("failed.original-action",eq(P.failed_strict,ft.build)&&eq(P.failed_strict,m.actions[3])
    &&P.failed_strict.status==="failed"&&P.failed_strict.exit_code!==0
    &&P.failed_strict.log_sha256===pins.failed_strict_log.sha256,P.failed_strict);
  test("runtime.strict-command",eq(P.strict.command,[rt.compiler,"-j1","-DwarningAsError=true","-o",t.object,t.source]),P.strict.command);
  test("runtime.replay-command",eq(P.replay.command,[rt.checker,mod]),P.replay.command);
  test("runtime.audit-command",P.audit.command.length===4
    &&eq(P.audit.command.slice(0,3),[rt.compiler,"-j1","-DwarningAsError=true"])
    &&P.audit.command[3].endsWith("/AuditTarget0.lean"),P.audit.command);
  test("result.same-unchanged-object",t.object_unchanged_after_replay===true&&t.object_unchanged===true
    &&t.source_unchanged===true&&t.strict_object_and_replayed_object_identical===true,t.object_sha256);
  test("result.source-identity",t.source_sha256===pins.source.sha256
    &&t.source.endsWith("/payload/sources/"+mod.replaceAll(".","/")+".lean")
    &&t.object.endsWith("/payload/lib/"+mod.replaceAll(".","/")+".olean"),{source:t.source,object:t.object});
  const auditText="import "+mod+"\n#print axioms "+ep+"\n";
  test("endpoint.imported-audit-source",P.audit_source===auditText&&t.audit_source_sha256===pins.audit_source.sha256,
    {text:auditText,qualification:"Axiom print only; complete type separately fixed by the exact compiled source/API."});
  function axioms(text) {
    return [...text.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)]
      .map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  }
  const sa=axioms(P.strict_log),aa=axioms(P.audit_log);
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  test("endpoint.one-each-standard-axioms",sa.length===1&&aa.length===1&&sa[0].name===ep&&aa[0].name===ep
    &&eq(sa,aa)&&sa[0].axioms.every(x=>allowed.has(x))&&new Set(sa[0].axioms).size===sa[0].axioms.length,{strict:sa,audit:aa});
  test("endpoint.receipt-axioms",sa.length===1&&eq(t.build_axioms,{[ep]:sa[0].axioms})
    &&eq(t.build_axioms,t.axioms),{build:t.build_axioms,imported:t.axioms});
  test("endpoint.no-untrusted-accepted-axiom",!/\b(sorryAx|sorry|admit|native_decide|implemented_by)\b/
    .test(P.strict_log+P.audit_log)&&P.replay_log==="","Failure log is excluded from the accepted target's audit.");
  test("scope.no-existing-proof-repetition",m.existing_pairs_compilation===false&&m.existing_pairs_replay===false
    &&m.graph_query_invoked===false&&m.normalization_export_invoked===false,
    {compile:m.existing_pairs_compilation,replay:m.existing_pairs_replay});
  test("scope.global-status",m.p196_status==="UNDECIDED",{p196:m.p196_status});
  test("gate.exact-existing-controller",pins.gate_source.git_blob==="3dbbd4bc26a1e82d2e1f5155fc3855a2749eee3e"
    &&sp.runner_sha256===pins.gate_source.sha256&&ctx.controller_sha256===pins.gate_source.sha256,pins.gate_source);
  test("gate.exact-existing-utility",pins.gate_utility.git_blob==="deed45c8ca9bcf6ae7815250c20e8e7b1945c673"
    &&sp.utility_sha256===pins.gate_utility.sha256,pins.gate_utility);
  const passingBoundary="            check_inputs()\n            target.update(status='passed', stage='complete', source_unchanged=True, object_unchanged=True,\n"
    +"                          strict_object_and_replayed_object_identical=True, completed_utc=utc())\n"
    +"            completed.append(name); record['completed_targets'] = list(completed)";
  test("gate.prefix-success-written-after-input-check",P.gate_utility.includes(passingBoundary),passingBoundary);
  const inputGuards=[
    'assert sha(out / "accepted_input_modules.json") == intake_modules_sha',
    'assert sha(intake.file_at(payload, binding["source"])) == binding["source_sha256"]',
    'assert sha(intake.file_at(payload, binding["object"])) == binding["object_sha256"]',
    'assert obj.is_file() and sha(obj) == generated[name]',
    'assert {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")} == expected'
  ];
  for(let i=0;i<inputGuards.length;i++)
    test("gate.full-input-guard."+i,P.gate_source.includes(inputGuards[i]),inputGuards[i]);
  const pub=P.publication,files=pub.files,byPath=new Map(files.map(x=>[x.path,x]));
  const targetRow=index.records.find(r=>r.role==="target");
  if(!targetRow.original_path||!targetRow.original_path.endsWith("/target-0.json"))
    throw Error("Exact original target-0 path required");
  const hp=targetRow.original_path.slice(0,-"target-0.json".length);
  test("publication.unique-paths",byPath.size===files.length,{files:files.length,unique:byPath.size});
  test("publication.original-native-run",pub.original_run===52180825476&&pub.original_job===161357617102
    &&pub.original_attempt===1&&pub.original_head.startsWith("4f9ec941"),
    {run:pub.original_run,job:pub.original_job,head:pub.original_head,attempt:pub.original_attempt});
  for(const row of index.records.filter(r=>r.original_path)) {
    const f=byPath.get(row.original_path);
    test("publication.original-text."+row.role,!!f&&f.git_blob_sha===row.pin.git_blob
      &&f.sha256===row.pin.sha256&&f.bytes===row.pin.bytes,{path:row.original_path,pin:row.pin});
  }
  for(const [name,r] of Object.entries(map)) for(const kind of ["source","object"]) {
    const rel="payload/"+r[kind],f=byPath.get(hp+rel);
    test("publication.accepted-input."+kind+"."+name,!!f&&f.sha256===r[kind+"_sha256"]
      &&P.artifacts[rel]===r[kind+"_sha256"],{path:hp+rel,pin:f?{git_blob:f.git_blob_sha,sha256:f.sha256,bytes:f.bytes}:null});
  }
  const sr=byPath.get(hp+"payload/sources/"+mod.replaceAll(".","/")+".lean");
  const ob=byPath.get(hp+"payload/lib/"+mod.replaceAll(".","/")+".olean");
  test("publication.accepted-source",!!sr&&sr.git_blob_sha===sourcePin.git_blob
    &&sr.sha256===sourcePin.sha256&&sr.bytes===sourcePin.bytes,sr);
  test("publication.passed-object",!!ob&&/^[0-9a-f]{40}$/.test(ob.git_blob_sha)&&ob.bytes>0
    &&ob.sha256===t.object_sha256&&P.artifacts["payload/lib/"+mod.replaceAll(".","/")+".olean"]===ob.sha256,ob);
  for(const [path,sha] of Object.entries(P.artifacts)) {
    const f=byPath.get(hp+path);
    test("publication.full-artifact-manifest."+path,!!f&&f.sha256===sha,{path,sha256:sha,git_blob:f?.git_blob_sha});
  }
  const expectedSources=[...Object.values(map).map(r=>"payload/"+r.source),
    ...order.map(name=>"payload/sources/"+name.replaceAll(".","/")+".lean")].sort();
  const actualSources=files.filter(f=>f.path.startsWith(hp+"payload/sources/")&&f.path.endsWith(".lean"))
    .map(f=>f.path.slice(hp.length)).sort();
  test("publication.exact-source-domain",eq(actualSources,expectedSources),{actual:actualSources.length,expected:expectedSources.length});
  const actualObjects=files.filter(f=>f.path.startsWith(hp+"payload/lib/")&&f.path.endsWith(".olean"))
    .map(f=>f.path.slice(hp.length)).sort();
  const requiredObjects=[...Object.values(map).map(r=>"payload/"+r.object),
    "payload/lib/"+mod.replaceAll(".","/")+".olean"];
  const permittedFailedObject="payload/lib/"+failed.replaceAll(".","/")+".olean";
  test("publication.object-domain-no-extra-import",requiredObjects.every(p=>actualObjects.includes(p))
    &&actualObjects.every(p=>requiredObjects.includes(p)||p===permittedFailedObject),
    {required:requiredObjects.length,actual:actualObjects.length,failed_object_present:actualObjects.includes(permittedFailedObject),
      qualification:"A failed compilation may emit a non-admitted object. Its existence grants no acceptance."});
  test("publication.no-toolchain-shadow",!files.some(f=>f.path.startsWith(hp+"payload/")
    &&/\/(Std|Init|Lean)(\/|[.])/.test(f.path)),"Official toolchain imports are not shadowed");
  for(const item of [...Object.values(sp.modules),...sp.evidence,...sp.support_files]) {
    const f=byPath.get(hp+"inputs/"+item.path);
    test("publication.frozen-input."+item.path,!!f&&f.sha256===item.sha256&&f.bytes===item.bytes,
      {path:item.path,sha256:item.sha256,bytes:item.bytes});
  }
  return {schema:"p196.foundation-first-target-of-failed-cohort.gate-record-verifier.v1",
    status:failures.length?"FAIL":"PASS_PREFIX_RECORDS_ONLY",
    check_count:checks.length,failures,checks,
    proposed_accepted_modules:[mod],proposed_accepted_endpoints:[ep],
    excluded_failed_module:failed,excluded_unrun_module:blocked,
    source:pins.source,object:ob?{git_blob:ob.git_blob_sha,sha256:ob.sha256,bytes:ob.bytes}:null,
    subject:{master:pins.master,target:pins.target,strict:pins.strict,replay:pins.replay,audit:pins.audit},
    axiom_audit:aa,root_whole_and_original_acquisition_authority_review_still_required:true,
    new_accepted_map_created:false,proof_replayed_by_reviewer:false,opaque_body_reads:0};
}