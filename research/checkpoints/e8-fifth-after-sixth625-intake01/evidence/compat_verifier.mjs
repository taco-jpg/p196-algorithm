function(inputs) {
  const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
  const checks=[];const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,detail});if(!pass)throw Error(id);};
  const C=x=>JSON.stringify(H.canon(x));const eq=(a,b)=>C(a)===C(b);
  for(const [role,r] of Object.entries(inputs)){const p=G.textPin(r.text);check("full_identity/"+role,eq(p,r.pin),p);}
  const j=k=>JSON.parse(inputs[k].text),carry=j("carry_map"),parent=j("parent_map"),req=j("required104"),plan=j("fifth_plan"),master=j("fifth_master"),artifact=j("fifth_transport");
  const name="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",sixth="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
  check("cardinalities",Object.keys(carry).length===624&&Object.keys(parent).length===625,{carry:624,parent:625});
  check("single_parent_addition",eq(Object.keys(parent).filter(n=>!(n in carry)).sort(),[sixth]),[sixth]);
  check("fifth_absent",!(name in parent)&&!(name in carry),name);
  for(const [n,r]of Object.entries(carry))check("complete_parent_inclusion/"+n,eq(r,parent[n]),{module:n,all_fields:true,comparison:"JSON value equality; original map bytes retained separately"});
  check("master_original_complete_map",eq(master.verified_import_bindings,carry),inputs.carry_map.pin);
  check("original_native_context",eq(plan.native_input,master.native_input_contract)&&plan.native_input.pairs===624,plan.native_input);
  check("plan_current_input_identity",plan.native_input.modules_sha256===inputs.carry_map.pin.sha256&&plan.native_input.source_plan_sha256===inputs.carry_plan.pin.sha256,plan.native_input);
  check("original_helper_preserved",plan.intake_sha256==="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",plan.intake_sha256);
  check("master_passed_only_fifth",master.status==="passed"&&master.proof_gate_status==="passed"&&eq(master.completed_targets,[name])&&eq(plan.target_order,[name]),master.completed_targets);
  check("no_accepted_proof_repetition",master.existing_pairs_compilation===false&&master.existing_pairs_replay===false&&master.graph_query_invoked===false,true);
  check("accepted_target_receipt",eq(master.targets[name],j("target_receipt"))&&master.targets[name].status==="passed",inputs.target_receipt.pin);
  check("exact_original_source_item",plan.modules[name].sha256===j("fifth_admission").source.sha256&&master.targets[name].object_sha256===j("fifth_admission").object.sha256,plan.modules[name]);
  check("two_endpoints",eq(plan.modules[name].endpoints,j("fifth_admission").public_types.map(r=>r.name)),plan.modules[name].endpoints);
  check("artifact_actual_bindings",artifact.execution_sha256===inputs.fifth_master.pin.sha256&&artifact.source_plan_sha256===inputs.fifth_plan.pin.sha256&&artifact.accepted_targets[name].receipt_sha256===inputs.target_receipt.pin.sha256,artifact);
  check("artifact_original_input624",artifact.baseline_pair_count===624&&artifact.baseline_modules_sha256===inputs.carry_map.pin.sha256&&artifact.baseline_source_plan_sha256===inputs.carry_plan.pin.sha256,true);
  const parentPlan=j("parent_plan");
  check("same_runtime",eq(parentPlan.runtime,plan.runtime),plan.runtime);
  check("same_limits",eq(parentPlan.limits,plan.limits),plan.limits);
  check("same_compiler_checker",master.compiler_sha256===parentPlan.runtime.compiler_sha256&&master.checker_sha256===parentPlan.runtime.checker_sha256,true);
  const seen=new Set(),active=new Set(),order=[];
  const visit=n=>{if(!n.startsWith("P196."))return;if(active.has(n))throw Error("cycle "+n);if(seen.has(n))return;check("dependency_exists/"+n,n in carry&&n in parent,n);active.add(n);for(const d of carry[n].imports)visit(d);active.delete(n);seen.add(n);order.push(n);};
  for(const d of plan.modules[name].imports)visit(d);
  check("derived104",order.length===104&&req.count===104,order.length);
  check("exact_required_names",eq([...seen].sort(),Object.keys(req.records).sort())&&eq([...seen].sort(),[...req.per_target[name]].sort()),order);
  for(const n of order)check("required_complete_record/"+n,eq(req.records[n],carry[n])&&eq(req.records[n],parent[n]),{module:n,all_fields:true});
  for(const [n,r]of Object.entries(parent))for(const d of r.imports)if(d.startsWith("P196."))check("parent_closed/"+n+"/"+d,d in parent,d);
  return {schema:"p196.e8.fifth-on-sixth626-original-context-compatibility.v1",status:"PASS_EXACT624_INCLUSION_AND104_IMPORT_CLOSURE_SOURCE_ONLY",checks,check_count:checks.length,all_checks_pass:true,derived_required_order:order,qualification:"No runtime626 map is created or admitted. Fifth retains its original Carry624 native context. Complete records compare by JSON values, with original serialized bytes retained. Sixth625 is the single prospective output parent.",runtime_actions:0,original_requests:0,opaque_reads:0,proof_invocations:0};
}
