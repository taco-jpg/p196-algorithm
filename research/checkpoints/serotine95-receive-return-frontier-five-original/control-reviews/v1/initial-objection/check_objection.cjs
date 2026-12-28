"use strict";
function check(inputs){
 const refs=inputs.references, by=Object.fromEntries(refs.map(r=>[r.id,r]));
 const current=JSON.parse(by["current:cases/run-52400079200/CASE.json"].content);
 const validator=by["current:validate_originals.py"].content;
 const baseline=JSON.parse(by["baseline:cases/run-52385031878/CASE.json"].content);
 const findings=[];
 function record(id,ok,detail){findings.push({id,pass:!!ok,detail});}
 record("literal_available_shape",validator.includes('available = {module: {"source": pair(row["source"]), "object": pair(row["object"])}'),"Validator builds source/object pairs.");
 record("literal_whole_dependency_comparison",validator.includes('available[dep] == provider["direct_dependency_pins"][dep]'),"Validator compares the complete source/object pair.");
 record("stage_object_projection_separate",validator.includes('{dep: available[dep]["object"] for dep in imports}'),"Stage records intentionally compare object-only pairs.");
 record("baseline_pair_schema",Object.values(baseline.providers[0].direct_dependency_pins).every(x=>x.source&&x.object),"Working baseline uses complete pairs.");
 const missing=[];
 for(const provider of current.providers)for(const dep of provider.imports){
  const value=provider.direct_dependency_pins[dep];
  const complete=value&&value.source&&value.object;
  record("current_dependency_pair:"+provider.module+"->"+dep,complete,"Current value keys: "+Object.keys(value||{}).sort().join(","));
  if(!complete)missing.push({module:provider.module,dependency:dep,current_value:value});
 }
 return {schema:"p196-current-receiver-initial-objection-checks-v1",status:missing.length?"BLOCKED":"NO_RECORDED_BLOCKER",checks_passed:findings.filter(x=>x.pass).length,checks_failed:findings.filter(x=>!x.pass).length,missing_pairs:missing,findings};
}
module.exports={check};
