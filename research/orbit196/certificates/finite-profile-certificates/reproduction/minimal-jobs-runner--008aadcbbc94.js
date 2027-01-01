async function runNative1MinimalJobsWrapperCase(observerSource,fixtureSource,materials){
 const F=Function(fixtureSource+";return{buildFinite196Native1Fixture,textPin,equal};")();
 const f=F.buildFinite196Native1Fixture(materials,{sourceReject:[2,5]});
 const jobs=JSON.parse(f.input.documents.jobs.raw);
 delete jobs.total_count;delete jobs.jobs[0].head_sha;delete jobs.jobs[0].run_attempt;
 const encode=v=>JSON.stringify(v,null,2)+"\n";
 const jobsRaw=encode(jobs);f.input.documents.jobs={raw:jobsRaw,pin:F.textPin(jobsRaw)};
 const custody=JSON.parse(f.input.documents.custody.raw);custody.documents.jobs=f.input.documents.jobs.pin;
 const custodyRaw=encode(custody);f.input.documents.custody={raw:custodyRaw,pin:F.textPin(custodyRaw)};
 const observer=Function(observerSource+";return observeFinite196Native1;")();
 const result=await observer(materials.planRaw,f.input,f.readMember);
 const expected={status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",candidates:4,types:14,audits:13,complete:true};
 const actual={status:result.status,candidates:result.admitted_source_count,types:result.admitted_full_types,audits:result.admitted_ordered_audits,complete:result.complete_batch};
 return{schema:"P196_FINITE196_NATIVE1_MINIMAL_JOBS_SYNTHETIC_V1",synthetic_only:true,source:F.textPin(observerSource),fixture:F.textPin(fixtureSource),case:"jobs wrapper has only jobs[]; job omits optional head_sha/run_attempt",expected,actual,pass:F.equal(expected,actual)&&result.findings.length===0&&f.getReads()===f.memberCount,comparisons:result.comparisons,findings:result.findings,whole_current_members_read:f.getReads(),member_count:f.memberCount,jobs_shape:{wrapper_fields:Object.keys(jobs),job_fields:Object.keys(jobs.jobs[0])},actual_observer_invocations:0,native_or_endpoint_actions:0};
}