function inspectA0Retry336OutputDelta(input,U){
  const checks=[];
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
  const same=(a,b)=>stable(a)===stable(b),git=r=>r.computed_git_blob||r.git_blob;
  const id=body=>U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
  const rows=Object.fromEntries(input.inverse.pairs.map(p=>[p.key,p]));
  const oldPins={verifier:"578d5779673f94bdb8b922d874387e157437c79c",template:"c07afbf94a91a4b94a3c2e0454226fba463246e3",contract:"00f17e59687bb4037da4f14e4a00b18a93247503"};
  const newPins={verifier:"70a49655cd73cb4afc3c0193911a2b9ab07b141b",template:"b99e69bac22239fa580ff1f90182f83926af4c56",contract:"bde9613cae779e377f907e3816fd43aa75a80177"};
  check("source-only schema and operations",input.schema==="p196-a0-retry336-output-delta-source-input-v1"&&Object.values(input.operations).every(n=>n===0));
  check("three complete pairs",input.inverse.pairs.length===3);
  check("canonical utility",same(id(input.utility.body),input.utility.record)&&git(input.utility.record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  let n=0;
  for(const p of input.inverse.pairs){
    check(p.key+" original identity",same(id(p.before),p.before_record)&&git(p.before_record)===oldPins[p.key]);
    check(p.key+" selected identity",same(id(p.after),p.after_record)&&git(p.after_record)===newPins[p.key]);
    let body=p.before;
    for(const s of p.stages){if(body.slice(s.offset_utf16,s.offset_utf16+s.before.length)!==s.before)throw Error("Forward span");body=body.slice(0,s.offset_utf16)+s.after+body.slice(s.offset_utf16+s.before.length);n++;}
    check(p.key+" full forward",body===p.after);
    for(const s of [...p.stages].reverse()){if(body.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("Inverse span");body=body.slice(0,s.offset_utf16)+s.before+body.slice(s.offset_utf16+s.after.length);}
    check(p.key+" full inverse",body===p.before);
  }
  check("eleven spans including nine verifier changes",n===11&&input.inverse.counts.stages===11&&rows.verifier.stages.length===9);
  new Function(rows.verifier.after+";return verifyA0Core14Actual;");
  check("syntax only, actual verifier not invoked",true);
  const oldT=JSON.parse(rows.template.before),t=JSON.parse(rows.template.after),oldC=JSON.parse(rows.contract.before),c=JSON.parse(rows.contract.after);
  const s=U.parseLosslessJSON(t.fixed_scope.body).value,oldS=U.parseLosslessJSON(oldT.fixed_scope.body).value,v=rows.verifier.after,producer=input.producer.controller;
  check("exact final scope",git(id(t.fixed_scope.body))==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94"&&git(t.fixed_scope.record)==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94");
  check("exact final producer",git(id(producer.body))==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"&&git(producer.record)==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f");
  check("final pins in verifier",v.includes('bytes:47596,git_blob:"78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"')&&v.includes('bytes:66072,git_blob:"8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94"'));
  check("repaired source and fixed input agree",git(s.targets[0].source)==="a6c205af60fc347466da55164a85034f67159923"&&git(s.fixed_input_files.find(x=>x.path===s.targets[0].source.path).record)===git(s.targets[0].source)&&v.includes('"Fixed input and selected source agree"'));
  check("original audit and both full7 statements literal",same(s.targets[0].audit,oldS.targets[0].audit)&&git(s.targets[0].audit)==="b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e"&&same(s.targets[0].full_statements,oldS.targets[0].full_statements)&&same(c.full_statements,oldC.full_statements));
  check("exact3 stages and25/62 to26/63 counts unchanged",same(c.exact_scope,oldC.exact_scope)&&same(c.stages.slice(1),oldC.stages.slice(1))&&git(c.stages[0].source)==="a6c205af60fc347466da55164a85034f67159923");
  check("both compiler observations literal",same(c.compiler,oldC.compiler)&&c.compiler.observation_count===2);
  check("all31 raw success members literal",same(c.success_raw_export,oldC.success_raw_export)&&c.success_raw_export.files===31&&new Set(c.success_raw_export.members).size===31);
  check("decoder and utility unchanged",same(c.console,oldC.console)&&same(t.byte_utility,oldT.byte_utility));
  check("all mandatory current authority unbound",same(t.external_expected,oldT.external_expected)&&Object.values(t.external_expected).every(x=>x===null)&&t.raw_files===null&&same(c.future,oldC.future)&&Object.values(c.future).every(x=>x===null));
  check("exact11/11 conservative debit",same(s.retry_budget.aggregate_debit,{wall_seconds:11,cpu_seconds:11})&&same(c.retry_budget,s.retry_budget));
  check("1200 cumulative target caps and1800 original caps",same(s.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&c.limits.overall_wall_seconds===1800&&c.limits.overall_cpu_seconds===1800);
  check("CPU nonmeasurement and no reset",s.retry_budget.budget_reset_between_stages===false&&s.retry_budget.aggregate_cpu_exact_measurement===null&&s.retry_budget.aggregate_cpu_debit_is_nonmeasurement===true);
  check("producer caps then subtracts prior",producer.body.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&producer.body.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&producer.body.includes('wall -= prior["wall_seconds"]')&&producer.body.includes('cpu -= prior["cpu_seconds"]'));
  check("producer emits history/budget in both receipts",producer.body.split('"prior_native_history": self.scope["retry_history"]').length===3&&producer.body.split('"prior_native_budget_debits": self.scope["retry_budget"]').length===3);
  check("remaining wall and CPU bounded1189",v.includes('availableGroupWall===1189 && availableGroupCPU===1189')&&v.includes('between(start.overall_remaining_seconds,0,availableGroupWall')&&v.includes('between(start.cpu_remaining_seconds,1,availableGroupCPU'));
  check("process timeout min formula literal",v.includes('const cap=name.startsWith("compiler-")?30:name==="03-audit"?60:1800;')&&v.includes('cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0'));
  check("final acceptance prior-inclusive wall",v.includes('between(a.aggregate_native_wall_seconds,0,availableGroupWall,"Final native wall plus prior11 is below cumulative1200",false,true)'));
  check("attempt and present acceptance exact prior joins",v.includes('checkPriorReceipt(attempt,"Attempt");')&&v.includes('checkPriorReceipt(needJSON("a0-core14-acceptance.json"),"Acceptance");')&&v.includes('same(r.prior_native_history,prior')&&v.includes('same(r.prior_native_budget_debits,budget'));
  check("original336 failed history remains diagnostic",same(c.retry_history,s.retry_history)&&s.retry_history.run_id===52067508855&&s.retry_history.job_id===160994461643&&s.retry_history.accepted_fresh_modules===0&&s.retry_history.context_after===null);
  check("prior diagnostic13 denied as current31",c.partial_failure.prior336_diagnostic.raw_files===13&&c.partial_failure.prior336_diagnostic.current_retry_input===false&&v.includes('e.run_id!==prior.run_id && e.job_id!==prior.job_id && e.source_commit!==prior.source_commit'));
  check("no fabricated CPU total",v.includes('prior_cpu_debit_is_measurement:false,final_cpu_measurement:null'));
  const segment=(body,a,b)=>{const i=body.indexOf(a),j=body.indexOf(b,i);if(i<0||j<=i)throw Error("Missing unchanged segment");return body.slice(i,j);};
  check("lossless timing parser unchanged",segment(v,"  const numericLexeme =","  const fingerprint =")===segment(rows.verifier.before,"  const numericLexeme =","  const fingerprint ="));
  check("raw extraction bijection unchanged",segment(v,'  require(obj(input.raw_files)','  let environment=null,affinity=null;')===segment(rows.verifier.before,'  require(obj(input.raw_files)','  let environment=null,affinity=null;'));
  check("partial failure still denies admission",v.includes('status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"')&&v.includes('full_component_admission:false'));
  check("all stages/observations/context still required",v.includes('require(haveParent && attempted.length===3')&&v.includes('keys(observedCompilers,["before-native","after-native"]')&&v.includes('same(a.final_context_records,finalEpoch,"Acceptance same final63 epoch")'));
  check("no sidecar, ledger or peer inflation",c.context.sidecar===null&&c.context.canonical_ledger_entries_added===0&&c.context.ledger_written===false&&input.producer.source_checker_reruns===0&&c.selected.source_peer_index===null);
  return{schema:"p196-a0-retry336-output-delta-source-checks-v1",status:"PASS_SOURCE_ONLY_UNBOUND",checks:checks.length,passed:checks.length,rows:checks,full_pairs:3,positioned_spans:11,actual_verifier_invocations:0,synthetic_actual_fixtures:0,component_source_suite_reruns:0,proof_suite_reruns:0,provider_operations:0,native_operations:0,ref_operations:0,verifier_entry:"verifyA0Core14Actual(input,U)",future_execution_bound:false};
}
