function reviewReceiverBinding(I,H) {
const checks=[], ck=(name,ok)=>checks.push({name,status:ok?"PASS":"FAIL"});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const b=I.binding.actual,f=I.binding.final,old=I.contract,current=I.binding.contract,ready=I.binding.readiness;
ck("binding_sole_core_parent",b.parents.length===1&&b.parents[0].sha===I.actual.sha);
ck("final_sole_binding_parent",f.parents.length===1&&f.parents[0].sha===b.sha);
const modifications=I.binding.delta.filter(d=>d.before),adds=I.binding.delta.filter(d=>!d.before);
ck("exact_documentary_delta",modifications.length===2&&adds.length===8&&modifications.map(x=>x.path.split("/").at(-1)).sort().join(",")==="READINESS.json,REVIEW_CONTRACT.json"&&adds.every(x=>x.path.startsWith(I.prefix+"/")));
const expected={...old,reviewed_source_commit:I.actual.sha};
ck("current_contract_only_source_binding",same(current,expected));
ck("current_readiness_core_inactive",ready.source_commit===I.actual.sha&&ready.activation_base===null&&ready.root_review===null&&ready.independent_review===null&&ready.native_processes===0&&ready.original_requests===0);
ck("bound_program_and_plan_pins",same(current.receiver_pin,H(I.receiver))&&same(current.validator_pin,H(I.validator))&&same(current.workflow_pin,H(I.workflow))&&same(current.prepared_plan_pin,H(I.plan)));
ck("receipt_only_final_delta",I.binding.final_delta.length===1&&I.binding.final_delta[0].before===null&&I.binding.final_delta[0].path===I.prefix+"/PUBLICATION_READBACK.json"&&I.binding.final_delta[0].after.sha===H(I.binding.receipt).git_blob);
ck("receipt_actual_body_pin",H(I.binding.receipt).git_blob===I.binding.receipt_pin.git_blob&&H(I.binding.receipt).sha256===I.binding.receipt_pin.sha256&&H(I.binding.receipt).bytes===I.binding.receipt_pin.bytes);
return {schema:"p196-native8-three-receiver-root-binding-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}
