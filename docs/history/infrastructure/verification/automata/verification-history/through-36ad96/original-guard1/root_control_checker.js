function reviewControls(m,s,a,w,c,b,t,sourceByModule,driverByModule,H) {
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 const pinEqual=(x,y)=>x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const jsonEqual=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 add("manifest-selection-build-order",jsonEqual(m.build_order,s.build_order));
 add("authority-source-order",jsonEqual(a.source_ids,m.build_order.map(x=>x.source.git_blob)));
 add("dependency-count",m.build_order.filter(x=>x.role==="dependency_cache_rebuild").length===13);
 add("new-count",m.build_order.filter(x=>x.role==="new_guard_source").length===4);
 add("literal-resource-limits",jsonEqual(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 add("source-byte-total",m.build_order.reduce((n,x)=>n+x.source.bytes,0)===433579);
 add("source-audits-total",m.build_order.reduce((n,x)=>n+x.audits.length,0)===280);
 add("current-consumed-803",m.current_consumption_context.git_blob==="84600e8b53a01159c7d3b4a7288729c092ffa789");
 add("five-type-drivers",t.drivers.length===5);
 add("seventy-nine-public-types",t.core.rows.length+t.new_modules.reduce((n,x)=>n+x.rows.length,0)===79);
 const seen=new Set(["Std","Lean"]);
 for(const [i,x] of m.build_order.entries()) {
   const raw=sourceByModule[x.module];
   add("source-pin:"+i,typeof raw==="string"&&pinEqual(H.textPin(raw),x.source));
   add("source-bundle:"+i,b.rows[i].full_source===raw&&b.rows[i].module===x.module);
   add("topological-imports:"+i,x.imports.every(y=>seen.has(y)));
   add("literal-imports:"+i,jsonEqual([...raw.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(z=>z[1]),x.imports));
   add("literal-options:"+i,jsonEqual(raw.split("\n").filter(z=>z.startsWith("set_option ")),x.options));
   add("literal-audits:"+i,jsonEqual(raw.split("\n").filter(z=>z.startsWith("#print axioms ")),x.literal_ordered_audits));
   add("module-path:"+i,x.relative_source===x.module.replaceAll(".","/")+".lean");
   if(i<13)add("fresh-historical-role:"+i,x.role==="dependency_cache_rebuild"&&x.historical_object_reuse===false&&x.expected_output_object_identity===null);
   else add("new-role:"+i,x.role==="new_guard_source"&&x.new_subject_index===i-13);
   seen.add(x.module);
 }
 for(const d of t.drivers) {
   const raw=driverByModule[d.module];
   add("driver-pin:"+d.module,pinEqual(H.textPin(raw),d.source));
   add("driver-example-count:"+d.module,[...raw.matchAll(/^example :/gm)].length===d.public_type_count);
   add("driver-ordered-audits:"+d.module,jsonEqual([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),d.audits));
   add("driver-no-proof-bypass:"+d.module,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(axiom|#eval)\b/m.test(raw));
 }
 for(const x of [t.core,...t.new_modules]) {
   const raw=sourceByModule[x.module];
   for(const row of x.rows)add("full-type-source-span:"+x.module+"."+row.name,raw.slice(row.source_start_utf16).replace(/^@\[simp\] /,"").slice(0,row.full_type.length)===row.full_type);
 }
 const rules=[
 ["source-process-single-loop",'receipt=invoke_original_guard(target,m["limits"],lean,imports,index)'],
 ["fresh-cache-empty",'imports.mkdir(exist_ok=False)'],
 ["fresh-import-check",'check((imports/(name.replace(".","/")+".olean")).read_bytes()'],
 ["only-success-ready",'if final["status"]=="PASS":'],
 ["failed-audit-removes-object",'final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'],
 ["uninvoked-import-blockers",'"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers'],
 ["separate-process-role-counts",'"dependency_cache_compiler_invocations":1 if dependency else 0'],
 ["confirmed-process-start",'save(folder/"PROCESS_STARTED.json"'],
 ["consume-before-entry",'save(folder/"SOURCE_CONSUMED.json"'],
 ["secret-sanitization",'("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN")'],
 ["exact-audit-names",'require([r["declaration"] for r in rows]==expected'],
 ["standard-axioms-only",'{"propext","Classical.choice","Quot.sound"}'],
 ["one-activation-parent",'[p["sha"] for p in commit["parents"]]==[stage]'],
 ["activation-only-file",'files[0]["status"]=="added"'],
 ["original-attempt-only",'run["run_attempt"]==a["run_attempt"]==1'],
 ["original-workflow-number",'run["run_number"]==a["workflow_run_number"]==1'],
 ["unmodified-historical-ledger",'"historical_registry_or_ledger_writes":0'],
 ["archive-byte-check",'total==pin["bytes"] and h.hexdigest()==pin["sha256"]'],
 ["same-object-type-check",'check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")']
 ];
 for(const [id,needle] of rules)add(id,c.includes(needle));
 add("no-controller-github-mutation",!/\b(?:PATCH|POST|DELETE|PUT)\b/.test(c));
 add("workflow-trigger-only-activation",w.includes("paths:\n      - research/checkpoints/494839-original-guard1/ACTIVATE.json"));
 add("workflow-read-permissions",w.includes("contents: read\n  actions: read"));
 add("workflow-no-checkout",!w.includes("actions/checkout"));
 add("workflow-original-only",w.includes("if: github.run_attempt == 1"));
 add("disabled-preparation",a.execution_authorized===false&&a.status==="DISABLED_PENDING_ROOT_FREEZE"&&c.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
 return {schema:"p196-original-guard-root-control-checks-v1",checks:checks.length,findings:checks.filter(x=>!x.pass),all_checks:checks,source_invocations:0};
}
