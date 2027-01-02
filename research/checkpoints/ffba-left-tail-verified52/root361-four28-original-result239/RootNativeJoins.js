function verifyRawProfileNativeJoins(I,H){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[],ck=(name,value)=>{checks.push({name,passed:!!value});if(!value)throw Error(name);};
 const parse=s=>Array.from(s.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g),m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
 for(const input of I.targets){
  const r=input.receipt,t=input.target,n=t.module;
  ck(n+" literal full statement commands",t.full_imported_type_assertions.length===5&&t.full_imported_type_assertions.every(a=>input.driver.text.includes(a.command)));
  ck(n+" independently parsed inline reports",eq(parse(r.stages.compile.stdout),r.inline_axiom_audit.reports));
  ck(n+" independently parsed imported reports",eq(parse(r.stages.imported_axiom_audit.stdout),r.imported_axiom_audit.reports));
  ck(n+" no source or import diagnostic",![r.stages.compile.stdout,r.stages.compile.stderr,r.stages.imported_axiom_audit.stdout,r.stages.imported_axiom_audit.stderr].some(s=>/error:|sorryAx|declaration uses 'sorry'/.test(s)));
  ck(n+" distinct successful native processes",new Set(Object.values(r.stages).map(s=>s.pid)).size===3);
  for(const key of ["compile_carrier","final_carrier"]){
   const c=r[key],a=I.artifacts.artifacts.find(a=>a.id===c.artifact_id);
   ck(n+" "+key+" actual immutable metadata",!!a&&!a.expired&&a.workflow_run.id===I.run.id&&a.workflow_run.head_sha===I.run.head_sha&&a.name===c.artifact_name&&a.size_in_bytes===c.outer_archive.bytes&&a.digest==="sha256:"+c.outer_archive.sha256);
  }
 }
 const p=I.targets[0].receipt,q=I.targets[1].receipt,dep=q.original_entry.resolved_project_providers_before_entry.filter(d=>d.kind==="PLANNED_EARLIER_FRESH_TARGET");
 ck("one actual selected parent",dep.length===1&&dep[0].module===p.module&&eq(dep[0].source,p.source)&&eq(dep[0].object,p.object));
 ck("consumer retained actual parent receipt",eq(dep[0].final_local_receipt,H(I.frames["target003-complete/receipt.json"].raw)));
 ck("consumer retained parent carriers",eq(dep[0].compile_carrier,p.compile_carrier)&&eq(dep[0].final_carrier,p.final_carrier));
 ck("consumer parent binding and successful custody",dep[0].original_binding_commit===p.original_entry.commit&&dep[0].resolution==="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED");
 ck("failed source preserved without object",I.failed.source.git_blob==="254c25062dc82d016a7abf0e12675cfd348e13c3"&&I.failed.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&I.failed.invocations===1&&!I.failed.object&&I.failed.stages.compile.exit_code===1);
 ck("dependent positive-even was not entered",I.summary.targets[1].source.git_blob==="78268db70b64ab9c6854d971555bd785f0248dda"&&I.summary.targets[1].status==="UNENTERED_BLOCKED"&&I.summary.targets[1].invocations===0&&eq(I.summary.targets[1].blocked_by,["P196.OriginalCountObserver.EvenZeroStockInverse"]));
 return{schema:"P196_ROOT_RAW_PROFILE_EXACT_NATIVE_JOINS_V1",checks,passed:checks.every(x=>x.passed),P196:"OPEN"};
}
