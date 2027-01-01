function runNative7StructureFieldCases(source,plan,eq){
 const start=source.indexOf('     fields("full-type receipt "+t.index,tr,');
 if(start<0)throw Error("exact receipt field block absent");
 const block=source.slice(start,source.indexOf(";",start)+1);
 if(!block.includes("structure_field_count:t.public_type_audit.structure_field_count"))throw Error("frozen-target adapter absent");
 const cases=[
  {name:"BaseSafety exact four projections",target_index:0,receipt_count:4,expected_accept:true},
  {name:"Prefix exact three projections",target_index:1,receipt_count:3,expected_accept:true},
  {name:"CycleBudget exact zero projections",target_index:3,receipt_count:0,expected_accept:true},
  {name:"BaseSafety old zero literal rejected",target_index:0,receipt_count:0,expected_accept:false},
  {name:"Prefix wrong four projections rejected",target_index:1,receipt_count:4,expected_accept:false},
  {name:"PositiveReturn extra projection rejected",target_index:2,receipt_count:1,expected_accept:false}
 ];
 const evaluate=Function("fields","t","tr","plan",block);
 const records=cases.map(c=>{
  const t=plan.targets[c.target_index];
  const tr={schema:"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",source:t.public_type_audit.source,limits:plan.limits,public_type_count:t.public_type_audit.public_type_count,structure_field_count:c.receipt_count,original_subject_proof_recompilations:0,accepted_provider_source_invocations:0,separate_official_object_checker:false};
  const checks=[];
  evaluate((label,actual,expected)=>{for(const[k,v]of Object.entries(expected))checks.push({name:label+" "+k,pass:eq(actual[k],v)});},t,tr,plan);
  const accepted=checks.every(x=>x.pass);
  return{...c,module:t.module,frozen_count:t.public_type_audit.structure_field_count,accepted,pass:accepted===c.expected_accept,checks};
 });
 return{schema:"P196_FINITE196_NATIVE7_STRUCTURE_FIELD_ADAPTER_CASES_V1",status:records.every(x=>x.pass)?"SIX_FOCUSED_CASES_PASS":"FOCUSED_FINDING",isolated_source_block:block,records,cases:records.length,passed:records.filter(x=>x.pass).length,actual_observer_invocations:0,original_evidence_reads:0,native_invocations:0,old_suite_reruns:0};
}