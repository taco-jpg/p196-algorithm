async function runFinite196Native3Focused(observerSource,fixtureSource,materials){
 const observe=Function(observerSource+";return observeFinite196Native3;")();
 const F=Function(fixtureSource+";return{buildFinite196Native3Fixture,equal,textPin};")();
 const cases=[
 {name:"four_current_pass_sixteen_types_fifteen_audits",spec:{},expected:{status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",count:4,types:16,audits:15,complete:true,restored:94}},
 {name:"last_source_rejects_three_qualified_predecessors_retained",spec:{sourceReject:[3]},expected:{status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",count:3,types:12,audits:11,complete:true,restored:94}},
 {name:"new_native2_provider93_scope_tamper_rejected",spec:{tamperRestore:true},expected:{status:"INVALID_EVIDENCE",count:0,types:0,audits:0,complete:true,restored:94}}
 ];
 const records=[];
 for(const c of cases){
  const f=F.buildFinite196Native3Fixture(materials,c.spec);
  const r=await observe(materials.planRaw,f.input,f.readMember);
  const got={status:r.status,count:r.admitted_source_count,types:r.admitted_full_types,audits:r.admitted_ordered_audits,complete:r.complete_batch,restored:r.restored_providers};
  records.push({name:c.name,pass:F.equal(got,c.expected)&&f.getReads()===f.memberCount,expected:c.expected,actual:got,comparisons:r.comparisons,read_count:f.getReads(),member_count:f.memberCount,findings:r.findings,dispositions:r.source_dispositions.map(x=>({index:x.index,status:x.status}))});
 }
 return{schema:"P196_NATIVE3_FOCUSED_SYNTHETIC_RESULTS_V1",synthetic_only:true,observer:F.textPin(observerSource),fixture:F.textPin(fixtureSource),cases:records.length,passed:records.filter(r=>r.pass).length,records,old_native2_cases_reexecuted:0,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0};
}
