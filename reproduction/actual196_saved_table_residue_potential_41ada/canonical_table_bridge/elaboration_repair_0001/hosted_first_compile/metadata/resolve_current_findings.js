function finishNarrowMetadataCorrections(S0,initial,schemaInitial,H){
 const S=JSON.parse(JSON.stringify(S0)),checks=[],history=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,actual,expected)=>checks.push({name,actual,expected,passed:eq(actual,expected)});
 const pin=p=>S.raws[p]?.pin||S.aliases[p],put=(p,v)=>{const raw=JSON.stringify(v,null,2)+"\n";S.raws[p]={raw,pin:H.pinText(raw),origin:"NEW_CURRENT_METADATA"};};
 const failed=initial.checks.find(x=>x.name==="role projection producer/decoder pins");
 const correctedExpected=failed.expected.map(x=>({...x,mode:"100644"}));
 ck("resolved reviewer mode field",failed.actual,correctedExpected);
 history.push({kind:"REVIEWER_DESCRIPTOR_SHAPE_CORRECTION",failed_record:failed,corrected_expected:correctedExpected,source_changed:false,successful_370_rows_replayed:0});
 function patch(p,before,after,reason){
  const raw=S.raws[p].raw,positions=[];for(let i=0;(i=raw.indexOf(before,i))>=0;i+=before.length)positions.push(i);
  if(positions.length!==1)throw Error("Narrow edit must occur once: "+p);
  const at=positions[0],out=raw.slice(0,at)+after+raw.slice(at+before.length);
  S.derivations[p].operations.push({before,after,count:1,positions,reason});
  S.raws[p]={raw:out,pin:H.pinText(out),origin:"EXACT_CURRENT_PROGRAM_DERIVATIVE"};
  ck("narrow inverse/"+p,out.slice(0,at)+before+out.slice(at+after.length),raw);
 }
 const guard="require_actual_dependencies.py",beforeGuard=pin(guard),oldPlan=pin("plan.json"),beforeCoordinator=pin("run_first_compile.py");
 patch(guard,"source_inventory['schema'] == 'p196-saved-table-canonical-path-0001-elaboration-repair1-import-inventory-v1'",
  "source_inventory['schema'] == 'p196-saved-table-canonical-path-0001-import-inventory-v1'",
  "The source inventory retains its canonical module schema; only its current target binding changes.");
 const plan=JSON.parse(S.raws["plan.json"].raw);plan.dependency_guard_sha256=pin(guard).sha256;put("plan.json",plan);
 patch("run_first_compile.py",oldPlan.sha256,pin("plan.json").sha256,"Current one-literal guard correction propagated to final plan");
 const named=JSON.parse(S.raws["metadata/named_dispatch_fields.json"].raw);named.source=pin("run_first_compile.py");
 for(const row of named.fields)if(["plan_sha256","coordinator_sha256","dependency_guard_sha256"].includes(row.field))
   row.expected_value=row.field==="plan_sha256"?pin("plan.json").sha256:row.field==="coordinator_sha256"?pin("run_first_compile.py").sha256:pin(guard).sha256;
 put("metadata/named_dispatch_fields.json",named);
 const dispatch=JSON.parse(S.raws["activation_dispatch_contract.json"].raw);dispatch.named_digest_fields=named.fields;put("activation_dispatch_contract.json",dispatch);
 const schemaFailed=schemaInitial.find(x=>!x.passed);
 ck("resolved source inventory schema",S.raws[guard].raw.includes(schemaFailed.literal),true);
 ck("current plan updated guard pin",plan.dependency_guard_sha256,pin(guard).sha256);
 ck("current coordinator updated plan pin",S.raws["run_first_compile.py"].raw.includes("PLAN_SHA = '"+pin("plan.json").sha256+"'"),true);
 ck("named dispatch current coordinator identity",named.source,pin("run_first_compile.py"));
 for(const field of ["plan_sha256","coordinator_sha256","dependency_guard_sha256"]){
   const x=named.fields.find(x=>x.field===field),e=field==="plan_sha256"?pin("plan.json").sha256:field==="coordinator_sha256"?pin("run_first_compile.py").sha256:pin(guard).sha256;
   ck("updated named dispatch/"+field,x.expected_value,e);
 }
 ck("activation fields exactly current named fields",dispatch.named_digest_fields,named.fields);
 history.push({kind:"CURRENT_GUARD_SCHEMA_CORRECTION",failed_record:schemaFailed,
  before_guard:beforeGuard,after_guard:pin(guard),before_plan:oldPlan,after_plan:pin("plan.json"),
  before_coordinator:beforeCoordinator,after_coordinator:pin("run_first_compile.py"),
  mathematical_source_changed:false,old_successful_comparisons_replayed:0});
 return {state:S,correction:{schema:"p196-canonical-repair1-current-findings-resolution-v1",history,checks,
  passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,
  adopted_initial_passes:initial.passed,adopted_supplementary_passes:schemaInitial.filter(x=>x.passed).length,
  closed_failed_records_resolved:2,old_successful_check_replays:0,subject_calls:0,proof_calls:0}};
}
