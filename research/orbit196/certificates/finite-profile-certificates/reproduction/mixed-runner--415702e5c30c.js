async function runFinite196Native2Mixed(observerSource,fixtureSource,materials){
 const observe=Function(observerSource+";return observeFinite196Native2;")();
 const F=Function(fixtureSource+";return{buildFinite196Native2Fixture,equal,textPin};")();
 const f=F.buildFinite196Native2Fixture(materials,{sourceReject:[2]});
 const r=await observe(materials.planRaw,f.input,f.readMember);
 const got={status:r.status,count:r.admitted_source_count,types:r.admitted_full_types,audits:r.admitted_ordered_audits,complete:r.complete_batch,restored:r.restored_providers};
 const expected={status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",count:3,types:7,audits:7,complete:true,restored:91};
 return{schema:"P196_NATIVE2_MIXED_SYNTHETIC_RESULT_V1",synthetic_only:true,name:"three_pass_one_rejected_one_blocked",observer:F.textPin(observerSource),fixture:F.textPin(fixtureSource),pass:F.equal(got,expected)&&f.getReads()===f.memberCount,expected,actual:got,comparisons:r.comparisons,read_count:f.getReads(),member_count:f.memberCount,findings:r.findings,dispositions:r.source_dispositions.map(x=>({index:x.index,status:x.status})),actual_observer_invocations:0,native_invocations:0,endpoint_requests:0,prior_cases_reexecuted:0};
}