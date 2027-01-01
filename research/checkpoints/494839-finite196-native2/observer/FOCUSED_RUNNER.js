async function runFinite196Native2Focused(observerSource,fixtureSource,materials){
 const observe=Function(observerSource+";return observeFinite196Native2;")();
 const F=Function(fixtureSource+";return{buildFinite196Native2Fixture,equal,textPin};")();
 const cases=[
 {name:"all_five_pass_exact91_minimal_jobs_wrapper",spec:{},expected:{status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",count:5,types:16,audits:16,complete:true,restored:91}},
 {name:"source1_rejects_three_dependent_subjects_uninvoked",spec:{sourceReject:[1]},expected:{status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",count:1,types:2,audits:2,complete:true,restored:91}},
 {name:"newly_admitted_native1_provider_scope_tamper",spec:{tamperRestore:true},expected:{status:"INVALID_EVIDENCE",count:0,types:0,audits:0,complete:true,restored:91}}
 ];
 const records=[];
 for(const c of cases){
  const f=F.buildFinite196Native2Fixture(materials,c.spec);
  const r=await observe(materials.planRaw,f.input,f.readMember);
  const got={status:r.status,count:r.admitted_source_count,types:r.admitted_full_types,audits:r.admitted_ordered_audits,complete:r.complete_batch,restored:r.restored_providers};
  const pass=F.equal(got,c.expected)&&f.getReads()===f.memberCount;
  records.push({name:c.name,pass,expected:c.expected,actual:got,comparisons:r.comparisons,read_count:f.getReads(),member_count:f.memberCount,all_current_members_read:r.all_current_members_read,findings:r.findings,dispositions:r.source_dispositions.map(x=>({index:x.index,status:x.status}))});
 }
 return{schema:"P196_NATIVE2_FOCUSED_SYNTHETIC_RESULTS_V1",synthetic_only:true,observer:F.textPin(observerSource),fixture:F.textPin(fixtureSource),cases:records.length,passed:records.filter(r=>r.pass).length,records,old_native1_cases_reexecuted:0,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0};
}