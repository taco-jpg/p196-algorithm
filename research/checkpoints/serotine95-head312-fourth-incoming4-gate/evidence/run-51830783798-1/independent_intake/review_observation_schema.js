"use strict";
function reviewHead749ObservationSchema(input) {
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 check("initial_failure_scope_exact",input.original_result.checks_failed===3&&input.original_result.blockers.length===3&&input.original_result.blockers.every(x=>x==="original_receipt_observation:undefined"));
 for(let i=0;i<3;i++){
  const entry=input.entries[i],raw=entry.receipt,observation=entry.observation,name=entry.path.replace(/^stages\//,"").replace(/\.json$/,"");
  const keys=[...new Set([...Object.keys(raw),...Object.keys(observation)])],different=keys.filter(k=>!eq(raw[k],observation[k]));
  check(name+":only_wrapper_name_differs",eq(different,["name"]));
  check(name+":wrapper_name_is_exact_path_and_kind",observation.name===name&&raw.kind===["compile","replay","audit"][i]&&name==="01-"+raw.kind);
  check(name+":authentic_receipt_has_no_name_property",!Object.prototype.hasOwnProperty.call(raw,"name"));
  const projected={...observation};delete projected.name;
  check(name+":all_original_receipt_fields_match_exactly",eq(raw,projected));
  check(name+":original_receipt_hash_unchanged",entry.actual_sha256===entry.expected_sha256);
 }
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-head749-original-observation-schema-continuation-v1",status:failed.length?"FAILED":"ORIGINAL_OBSERVATION_WRAPPER_DIFFERENCE_EXACTLY_BOUND",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.id),scope:"Only the three saved-observation versus authentic-receipt comparisons are continued. The original wrapper name is bound to the actual filename and receipt kind; no actual receipt field is removed or modified.",original_core_validator_reexecutions:0,original_member_reinflations:0,original_artifact_requests:0,native_calls:0};
}
