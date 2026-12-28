return function(old,s) {
const checks=[],o=old.files,n=s.files,op=s.operation,a=o["run_first_compile.py"].raw,b=n["run_first_compile.py"].raw;
const eq=(id,actual,expected)=>checks.push({id,actual,expected,pass:JSON.stringify(actual)===JSON.stringify(expected)});
eq("unique_old_literal",a.split(op.before).length-1,1);eq("unique_new_literal",b.split(op.after).length-1,1);
eq("exact_forward",a.replace(op.before,op.after)===b,true);eq("exact_inverse",b.replace(op.after,op.before)===a,true);
eq("all_other_bytes_identical",a.replace(op.before,"<LIST>")===b.replace(op.after,"<LIST>"),true);
const consumed=JSON.parse(b.match(/plan\['endpoints'\] == (\[[^\n]+\]) and/)[1]);
eq("consumed_guard_equals_unchanged_plan",consumed,old.plan.endpoints);eq("consumed_guard_equals_accepted_source_API",consumed,old.config.qualified_endpoints);
eq("exact_equality_guard_preserved",b.includes("plan['endpoints'] == "+op.after+" and"),true);
const pd=JSON.parse(o["derivations/run_first_compile.py.json"].raw),nd=JSON.parse(n["derivations/run_first_compile.py.json"].raw);
eq("prior_derivation_prefix_identical",JSON.stringify(nd.operations.slice(0,-1))===JSON.stringify(pd.operations),true);
eq("only_new_tail",nd.operations.at(-1),op);eq("current_derivation_pin",nd.current_pin,n["run_first_compile.py"].pin);
eq("coordinator_operation_count",nd.operation_count,pd.operation_count+1);eq("coordinator_substitutions",nd.substitutions,pd.substitutions+1);
const pa=JSON.parse(o["metadata/program_source_derivations.json"].raw),na=JSON.parse(n["metadata/program_source_derivations.json"].raw);
eq("current_aggregate_coordinator_exact",JSON.stringify(na.programs["run_first_compile.py"])===JSON.stringify(nd),true);
eq("other_program_derivations_identical",Object.keys(pa.programs).filter(k=>k!=="run_first_compile.py").every(k=>JSON.stringify(pa.programs[k])===JSON.stringify(na.programs[k])),true);
eq("cumulative_operations",na.operations,pa.operations+1);eq("cumulative_substitutions",na.substitutions,pa.substitutions+1);
eq("only_operative_program_changed",Object.keys(pa.programs).filter(k=>o[k].pin.git_blob!==n[k].pin.git_blob),["run_first_compile.py"]);
for(const path of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){
 const pd=JSON.parse(o[path].raw),nd=JSON.parse(n[path].raw);
 eq(path+"_coordinator",nd.bindings.find(z=>z.field==="coordinator_sha256").identity,n["run_first_compile.py"].pin);
 eq(path+"_others_unchanged",JSON.stringify(nd.bindings.filter(z=>z.field!=="coordinator_sha256"))===JSON.stringify(pd.bindings.filter(z=>z.field!=="coordinator_sha256")),true);
}
eq("dispatch_source",JSON.parse(n["metadata/named_dispatch_fields.json"].raw).source,n["run_first_compile.py"].pin);
eq("plan_bytes_identical",n["plan.json"].raw===o["plan.json"].raw,true);
eq("current_mathematical_source_identity",s.correction.current_source,old.config.source);
eq("historical_blocked_packet",s.correction.blocked_commit,"fa003dc8c53d4c9fd07d1d4cc5a7c7905c666de6");
eq("old_validators_replayed",s.correction.prior_author_checks.replayed,0);eq("subject_calls",s.correction.subject_calls,0);
return {schema:"p196.nine_alias.endpoint_guard_C01.current_delta_checks.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,old_validators_replayed:0,subject_evaluations:0};
};
