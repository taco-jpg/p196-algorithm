function checkCausalLedgerRepair(input,H){
 const old=input.old_helper,fixed=input.fixed_helper,p=JSON.parse(input.policy),l=JSON.parse(input.ledger),s=JSON.parse(input.summary),a=JSON.parse(input.adoption);
 const ck=[], check=(label,ok)=>ck.push({label,passed:ok===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
 const oldComparison='and all(same(c["Root_adoption_outcome"], summary["targets"][c["original_target_index"] - 1]) for c in contracts),';
 const newComparison='and all(same(c["Root_adoption_outcome"], ledger["entries"][c["original_target_index"] - 2]) for c in contracts),';
 check("exact predecessor helper",H(old).git_blob==="9b40da972fa1ae3e5c225d2eda8ca9cf75bb6f5c");
 check("exact successor helper",H(fixed).git_blob==="0255efdab4589fc05cb0c5545e59479485714c98");
 check("one-span forward/inverse",old.split(oldComparison).length===2&&fixed.split(newComparison).length===2&&old.replace(oldComparison,newComparison)===fixed&&fixed.replace(newComparison,oldComparison)===old);
 const start='    require(ledger["schema"] == "P196_CAUSAL_CURRENT12_ZERO_ENTRY_LEDGER_V1"',end='            "the original three-source zero-entry ledger differs")';
 const extract=t=>{const i=t.indexOf(start),j=t.indexOf(end,i);if(i<0||j<0)throw Error("Missing precise runtime guard");return t.slice(i,j+end.length);};
 check("entire runtime guard differs only in its exact outcome join",extract(old).replace(oldComparison,newComparison)===extract(fixed));
 const ids=["0bbb3d636457794a2c78b871bd5b1232e62509af","4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb","936e2df6389e74e4d020f2faee2bf9aea77d8f0f","9db953ecf6fdbe4ab107beeda095cc908102065d"];
 function actualPredicates(ledger,policy,summary,adoption,useFixed){
  const pins=policy.pins,contracts=policy.source_contracts;
  return [
   ["schema",ledger.schema==="P196_CAUSAL_CURRENT12_ZERO_ENTRY_LEDGER_V1"],
   ["typed exact run",typeof ledger.run_id==="string"&&ledger.run_id==="53206568990"],
   ["typed exact job",Number.isInteger(ledger.job_id)&&ledger.job_id===164765538791],
   ["attempt",ledger.run_attempt===1],
   ["head",ledger.head==="c48d0824a86783bcaad5583a4ccbf4a35861e5ca"],
   ["terminal completion",ledger.terminal_status==="completed"],
   ["complete summary identity",same(ledger.terminal_summary,pins.terminal_summary)],
   ["complete original log identity",same(ledger.terminal_log,policy.original_log)],
   ["complete validator identity",same(ledger.validator,adoption.validator)],
   ["complete checks identity",same(ledger.checks,adoption.checks)],
   ["three exact entries",ledger.entries.length===3],
   ["exact source order",same(ledger.entries.map(v=>v.source.git_blob),ids.slice(1))],
   ...contracts.map(c=>["complete outcome "+c.original_target_index,same(c.Root_adoption_outcome,useFixed?ledger.entries[c.original_target_index-2]:summary.targets[c.original_target_index-1])])
  ];
 }
 const oldTruth=actualPredicates(l,p,s,a,false),newTruth=actualPredicates(l,p,s,a,true);
 check("all twelve unchanged runtime predicates pass",oldTruth.slice(0,12).every(x=>x[1]));
 check("measured predecessor rejects all three unlike summary comparisons",oldTruth.slice(12).length===3&&oldTruth.slice(12).every(x=>x[1]===false));
 check("successor actual comparison semantics pass all15 predicates",newTruth.length===15&&newTruth.every(x=>x[1]));
 for(const c of p.source_contracts){
  const row=s.targets[c.original_target_index-1],entry=l.entries[c.original_target_index-2],binding=JSON.parse(c.original_binding_full_utf8);
  check("independent complete summary row "+c.original_target_index,same(row,c.original_summary_row));
  check("independent original zero-entry disposition "+c.original_target_index,row.invocations===0&&Number.isInteger(row.invocations)&&row.original_entry===null&&row.status==="UNENTERED_BLOCKED"&&row.verification_status===null&&!["stages","object","object_versions","compile_carrier","final_carrier"].some(k=>k in row));
  check("ledger source/summary association "+c.original_target_index,same(entry.source,row.source)&&entry.module===row.module&&entry.invocations===0&&entry.original_entry===null&&same(entry.blocked_by,row.blocked_by)&&same(entry.terminal_summary,p.pins.terminal_summary));
  check("original complete binding identity "+c.original_target_index,same(H(c.original_binding_full_utf8),c.original_binding_identity)&&Object.keys(binding).length===31&&typeof binding.run_id==="string"&&binding.run_id===p.original_run_id&&same(binding.source,c.source));
  check("ledger binding/creation/custody join "+c.original_target_index,entry.original_root_binding.creation_commit===c.original_binding_commit&&entry.original_root_binding.path===c.original_global_path&&same(entry.original_root_binding.identity,c.original_binding_identity)&&same(entry.original_root_binding.custody,p.pins[c.original_creation_pin_key]));
 }
 const clone=x=>JSON.parse(JSON.stringify(x)),mutants=[];
 const add=(name,mutate)=>{const z={ledger:clone(l),policy:clone(p),summary:clone(s),adoption:clone(a)};mutate(z);let accepted=false;try{accepted=actualPredicates(z.ledger,z.policy,z.summary,z.adoption,true).every(x=>x[1]);}catch(_){accepted=false;}mutants.push({name,rejected:!accepted});};
 const fields=["schema","run_id","job_id","run_attempt","head","terminal_status"];
 for(const f of fields)add("ledger "+f,z=>{z.ledger[f]=f==="job_id"?"164765538791":f==="run_id"?53206568990:f==="run_attempt"?2:"wrong";});
 for(const f of ["terminal_summary","terminal_log","validator","checks"])add("ledger complete "+f,z=>{z.ledger[f].sha256="0".repeat(64);});
 add("ledger count",z=>{z.ledger.entries.pop();});add("ledger order",z=>{z.ledger.entries.reverse();});
 for(let i=0;i<3;i++){
  add("old wrong summary wrapper "+i,z=>{z.policy.source_contracts[i].Root_adoption_outcome=clone(z.summary.targets[i+1]);});
  add("policy complete creation commit "+i,z=>{z.policy.source_contracts[i].Root_adoption_outcome.original_root_binding.creation_commit="0".repeat(40);});
  add("policy complete continuation rule "+i,z=>{z.policy.source_contracts[i].Root_adoption_outcome.continuation_rule+=" altered";});
  add("policy original index "+i,z=>{z.policy.source_contracts[i].original_target_index=i+1;});
 }
 check("all24 exact-runtime semantic mutants rejected",mutants.length===24&&mutants.every(x=>x.rejected));
 return{schema:"ENV_CAUSAL_LEDGER_EXACT_RUNTIME_PREDICATE_CHECKS_V1",status:ck.every(x=>x.passed)?"PASS":"FAIL",comparisons:ck.length,checks:ck,old_runtime_truth_table:oldTruth,corrected_runtime_truth_table:newTruth,negative_fixtures:mutants,negative_rejections:mutants.filter(x=>x.rejected).length,original_inputs_unchanged:true,Python_or_native_execution:false};
}
