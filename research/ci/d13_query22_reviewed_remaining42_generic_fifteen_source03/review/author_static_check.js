function source03Integration(A){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),groups=[],failures=[];
 let comparisons=0;
 function test(id,ok,detail){comparisons++;if(!ok)failures.push({id,detail});}
 function group(id,fn){const before=comparisons,nfail=failures.length;fn();groups.push({id,comparisons:comparisons-before,failures:failures.length-nfail});}
 const c=A.caller,b=A.baseline,p=A.plan,s=A.stage,cfg=A.cfg,ps=A.programPins,order=c.target_order;
 group("current-cohort",()=>{
  test("branch-parent",c.branch===cfg.branch&&c.parent_commit===cfg.parent&&p.parent===cfg.parent&&p.parent_tree===cfg.parent_tree);
  test("guard-owner",p.guard_label_only===cfg.guard&&!p.guard_created&&!p.ref_created&&p.activation_owner==="Root");
  test("42-order",eq(order,b.target_order)&&order.length===42&&new Set(order).size===42);
  test("72-selectors",order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===72&&p.counts.audits===72);
  test("412-modules",eq(c.modules,b.modules)&&Object.keys(c.modules).length===412);
  test("1004-files",Object.keys(A.context.files).length===1004);
  test("1046-construction",eq(c.files,s.expected_files)&&Object.keys(c.files).length===1046);
  for(const[path,value]of Object.entries(A.context.files))test("accepted-file:"+path,eq(c.files[path],value));
  for(let i=0;i<order.length;i++){
   const m=order[i],t=c.targets[m],r=A.records.targets[i];
   test("record:"+i,r.module===m&&t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path&&eq(t.endpoints,r.endpoints)&&eq(t.imports,r.imports)&&eq(t.audit,r.audit));
   test("unaccepted:"+i,!Object.prototype.hasOwnProperty.call(c.modules,m));
   test("imports:"+i,t.imports.every(x=>Object.prototype.hasOwnProperty.call(c.modules,x)||order.slice(0,i).includes(x)));
   test("staged:"+i,eq(c.files[t.source],{sha256:t.source_sha256,bytes:t.source_bytes})&&!Object.prototype.hasOwnProperty.call(A.context.files,t.source));
   test("audit-imports-literal:"+i,eq(t.audit,b.targets[m].audit)&&eq(t.imports,b.targets[m].imports)&&eq(t.endpoints,b.targets[m].endpoints));
   if(i)test("suffix-literal:"+i,eq(t,b.targets[m])&&eq(r,A.baselineRecords.targets[i]));
  }
  test("source03",c.targets[order[0]].source_blob==="de6cd74622a2cb81296471e9a7057117f7592751"&&c.targets[order[0]].source_bytes===296453);
 });
 group("public-file-identities",()=>{
  const rows=new Map(A.rows.map(x=>[x.path,x]));
  for(const[path,pin]of Object.entries(b.public_files))test("old:"+path,eq(c.public_files[path],pin));
  for(const[path,pin]of Object.entries(c.public_files)){const r=rows.get(path);test("current:"+path,!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes);}
  test("exact-public-shapes",Object.values(c.public_files).every(x=>Object.keys(x).length===2&&typeof x.sha256==="string"&&Number.isInteger(x.bytes)));
 });
 group("helper-and-historical-contracts",()=>{
  test("controller",c.controller_sha256===ps.gate.sha256);
  test("wrapper",eq(c.restoration_helper,ps.wrapper)&&A.programs.wrapper.includes(ps.publication_helper.sha256));
  test("publication",eq(c.publication_helper,ps.publication_helper)&&A.programs.gate.includes(ps.publication_helper.sha256)&&A.programs.report.includes(ps.publication_helper.sha256));
  test("inventory",A.programs.publication_helper.includes(A.recordsPin.blob)&&A.programs.publication_preflight.includes(A.recordsPin.blob));
  test("helper-literals",A.programs.selected_hosted_helper.includes(cfg.copy_operation_id)&&A.programs.selected_adjacent_helper.includes(cfg.adjacent_copy_operation_id)&&A.programs.selected_adjacent_helper.includes(cfg.guard));
  test("dual-plan",A.dual.copy_operation_id===cfg.copy_operation_id&&A.dual.native_guard===cfg.guard);
  test("adjacent-plan",A.adjacent.copy_operation_id===cfg.adjacent_copy_operation_id&&A.adjacent.native_guard===cfg.guard);
  test("33-groups",eq(c.accepted_after322_groups,b.accepted_after322_groups)&&c.accepted_after322_groups.length===33);
  test("local-groups",eq(c.local_original_entries,b.local_original_entries)&&eq(c.local_original_scalar_copy,b.local_original_scalar_copy));
  test("old-control02-history",eq(c.query22_reviewed_remaining42_generic_fifteen_source02_control02_preparation,b.query22_reviewed_remaining42_generic_fifteen_source02_control02_preparation));
  test("resource-limits",eq(p.limits,A.baselinePlan.limits));
  test("declared-exact-deltas",A.deltas.every(d=>d.forward_exact===true&&d.inverse_exact===true));
 });
 group("checkout-and-workflow",()=>{
  test("ancestry",c.original_source_commit===b.original_source_commit&&A.ancestors.length===15&&A.ancestors.at(-1)===c.original_source_commit);
  test("depth16",A.checkout.includes("--depth=16")&&A.checkout.includes('test "$(git rev-list --count HEAD)" = 16')&&!A.checkout.includes("--depth=14"));
  test("single-fetch",A.checkout.split(" fetch ").length-1===1&&A.checkout.includes("--no-tags --no-recurse-submodules --depth=16 --filter=blob:none")&&!A.checkout.includes("refs/heads/*"));
  test("embedded-checkout",A.workflow.includes(A.indent(A.checkout)));
  test("embedded-preflight",A.workflow.includes(A.indent(A.programs.publication_preflight)));
  test("workflow-paths",[cfg.branch,cfg.workflow_path,cfg.package+"/**"].every(x=>A.workflow.includes(x)));
  test("workflow-hashes",[A.callerPin.sha256,A.envelopePin.sha256,A.manifestPin.sha256,A.checkoutPin.sha256,ps.report.sha256,ps.publisher.sha256,A.gateDelta.sha256].every(x=>A.workflow.includes(x)));
  test("gate-delta-path",A.workflow.includes('root/"deltas/GATE.json"'));
  test("limits",A.workflow.includes("timeout-minutes: 165")&&A.workflow.includes("timeout-minutes: 155")&&A.workflow.includes("ulimit -v 8388608"));
  test("cleanup",A.workflow.includes("Remove checkout credentials")&&A.workflow.includes("git config --local --unset-all http.https://github.com/.extraheader || true"));
 });
 group("external-envelope-and-manifest",()=>{
  const e=A.envelope,paths=new Set(A.manifest);
  test("external",!c.public_files[e.repository_path]&&e.repository_path===cfg.package+"/CALLER_ENVELOPE.json");
  test("caller",e.source_pins.blob===A.callerPin.blob&&e.source_pins.sha256===A.callerPin.sha256&&e.source_pins.bytes===A.callerPin.bytes);
  test("42-72-guard",e.endpoint_audit_count===72&&e.native_guard===cfg.guard&&e.inventory_blob===A.recordsPin.blob&&eq(e.target_order,order)&&e.branch===cfg.branch);
  test("helper",["blob","sha256","bytes"].every(k=>e.publication_helper[k]===ps.publication_helper[k]));
  test("public-coverage",Object.keys(c.public_files).every(x=>paths.has("/"+x)));
  test("external-coverage",[A.callerPin.path,A.envelopePin.path,A.manifestPin.path,A.checkoutPin.path,cfg.workflow_path,"lean/lean-toolchain",".gitattributes",".gitignore","AGENTS.md"].every(x=>paths.has("/"+x))&&paths.has("/"+cfg.report_prefix+"/**"));
  test("sorted-unique",eq(A.manifest,[...paths].sort()));
  test("size",A.callerPin.bytes<=33554432&&A.manifestPin.bytes<=2097152&&A.envelopePin.bytes<=8388608&&A.sizing.planning_budget_below_default);
 });
 group("closed-custody",()=>{
  test("control02-closed",A.closed.counts.log===1&&A.closed.counts.carrier===0&&A.closed.counts.decode===0&&A.closed.accepted_targets.length===0);
  test("new-authority-zero",!cfg.guard_created&&!cfg.ref_created&&cfg.activation_owner==="Root");
 });
 return{schema:"p196.source03-author-integration-checks.v1",status:failures.length?"FAIL":"PASS",effective_checks:comparisons,groups,failures,adopted_program_checks:{author:365,independent:384,repeated:false},operations:{helper:0,original:0,decoder:0,compiler:0,replay:0,audit:0,ref:0}};
}
