return function validateRepair(I,H) {
  const checks=[];
  function check(name,ok){checks.push({name,pass:ok===true});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("original raw source identity",eq(H.identity(I.before),I.originalIdentity));
  check("repaired raw source identity",eq(H.identity(I.after),I.repairedIdentity));
  let forward=I.before;
  for(const e of I.edits){const count=forward.split(e.from).length-1;check("forward occurrences "+e.label,count===e.count);forward=forward.split(e.from).join(e.to);}
  check("complete forward equality",forward===I.after);
  let inverse=I.after;
  for(const e of [...I.edits].reverse()){const count=inverse.split(e.to).length-1;check("inverse occurrences "+e.label,count===e.count);inverse=inverse.split(e.to).join(e.from);}
  check("complete inverse equality",inverse===I.before);
  check("four edit operations",I.edits.length===4);
  check("five edited sites",I.edits.reduce((s,e)=>s+e.count,0)===5);
  const re=/^(?:(private)\s+)?(def|abbrev|inductive|theorem)\s+([A-Za-z0-9_]+)/gm;
  function declarations(raw){const hits=[...raw.matchAll(re)];return hits.map((m,i)=>{const end=hits[i+1]?.index??raw.indexOf("#print axioms");const text=raw.slice(m.index,end<0?raw.length:end);return {name:m[3],kind:m[2],private:!!m[1],text,statement:m[2]==="theorem"?text.slice(0,text.indexOf(":= by")+5):null};});}
  const before=declarations(I.before),after=declarations(I.after);
  check("46 declarations retained",before.length===46&&after.length===46);
  check("ordered declaration headers retained",eq(before.map(x=>[x.name,x.kind,x.private]),after.map(x=>[x.name,x.kind,x.private])));
  for(let i=0;i<before.length;i++){
    const b=before[i],a=after[i];
    if(b.kind==="theorem"){check("unchanged theorem statement "+b.name,b.statement===a.statement);if(!b.private)check("unchanged public proof body "+b.name,b.text===a.text);}
    else check("unchanged definition "+b.name,b.text===a.text);
  }
  const changed=before.filter((b,i)=>b.kind==="theorem"&&b.text!==after[i].text).map(x=>x.name);
  check("only three private proof bodies changed",eq(changed,["resolve_exact","capture_from_exact","child_numeric"]));
  const imports=raw=>raw.split("\n").filter(x=>x.startsWith("import "));
  check("direct import unchanged",eq(imports(I.before),imports(I.after)));
  check("only accepted Prefix direct import",eq(imports(I.after),["import P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation"]));
  check("31 accepted import rows",I.oldInventory.modules.length===31&&I.inventory.modules.length===31);
  for(let i=0;i<31;i++)check("exact accepted import row "+i,eq(I.oldInventory.modules[i],I.inventory.modules[i]));
  check("31/32 inventory scope",I.inventory.accepted_import_module_count===31&&I.inventory.pending_import_module_count===0&&I.inventory.all_import_module_count===31&&I.inventory.target_closure_module_count===32);
  check("repaired inventory source pin",eq(I.inventory.source,I.repairedIdentity));
  check("new target remains uncompiled",I.inventory.target_compiled===false&&I.inventory.actual_object===null&&I.inventory.actual_compile_receipt===null);
  check("exact three ordered public endpoints",eq(before.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name),I.endpoints));
  check("print directives unchanged",eq(I.before.split("\n").filter(x=>x.startsWith("#print axioms ")),I.after.split("\n").filter(x=>x.startsWith("#print axioms "))));
  check("all options unchanged",eq(I.before.split("\n").filter(x=>x.startsWith("set_option ")),I.after.split("\n").filter(x=>x.startsWith("set_option "))));
  check("no sorry admit custom axiom unsafe or native_decide",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(I.after));
  check("typed ledger equality present",I.after.includes("have hvalue : value = pool literal.1 := hv.2"));
  check("constructor split present",I.after.includes("| nil => cases event <;> cases hcheck"));
  check("old invalid Bool projection absent",!I.after.includes("Bool.and_eq_true.mp"));
  check("two exact Bool iff projections",(I.after.match(/Bool\.and_eq_true_iff\.mp/g)||[]).length===2);
  check("official Bool iff API source",I.boolSelection.selections.some(x=>x.text.includes("theorem and_eq_true_iff {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true :=")));
  check("official CNF append API source",I.relabelSelection.selections.some(x=>x.text.includes("theorem relabel_append : relabel r (f1 ++ f2) = relabel r f1 ++ relabel r f2")));
  check("CNF rewrite precedes relabel unfolding",I.after.includes("rw [childBody, Std.Sat.CNF.relabel_append, state_numeric]\n  simp only [Std.Sat.CNF.relabel,"));
  check("genuine published failure source pin",I.failure.source_sha256===I.originalIdentity.sha256);
  check("genuine failure is rejected",I.failure.status==="REJECTED_LEAN_ELABORATION_FAILURE_SOURCE_REPAIR_REQUIRED"&&I.failure.compiler_returncode===1&&I.failure.actual_object===null&&I.failure.proof_acceptance===false);
  check("five original error locations",eq(I.failure.error_lines,[133,175,182,202,356]));
  check("original intake closed 1/1",I.failure.original_log_requests===1&&I.failure.decoder_invocations===1&&I.failure.original_intake_closed===true);
  check("published original artifact remains unread",I.failure.original_artifact.status==="UNREAD"&&I.failure.original_artifact.reads===0);
  check("published failure compiler log exact",eq(H.identity(I.compilerLog),I.compilerLogIdentity));
  check("published failed receipt exact",eq(H.identity(I.receipt),I.receiptIdentity));
  check("same strict resource limits",I.resources.timeout_seconds===60&&I.resources.virtual_memory_limit_bytes===8589934592&&I.resources.lean_threads===1);
  for(const line of [133,175,182,202,356])check("published diagnostic line "+line,I.compilerLog.includes(".lean:"+line+":"));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-native-lookup-elaboration-repair1-source-metadata-validation-v1",status:failed.length?"FAIL_SOURCE_METADATA":"PASS_SOURCE_METADATA_ONLY",checks,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,source_evaluations:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_calls:0,metadata_only:true,target_compilation_asserted:false};
};
