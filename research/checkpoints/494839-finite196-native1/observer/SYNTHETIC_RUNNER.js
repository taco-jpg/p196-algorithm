async function runFinite196Native1Synthetic(observerSource,fixtureSource,materials){
 const observer=Function(observerSource+";return observeFinite196Native1;")();
 const F=Function(fixtureSource+";return{buildFinite196Native1Fixture,equal,textPin};")(),factory=F.buildFinite196Native1Fixture;
 const cases=[
  {
    "name": "all_six_pass",
    "spec": {},
    "expected": {
      "status": "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",
      "count": 6,
      "types": 17,
      "audits": 16,
      "complete": true
    }
  },
  {
    "name": "four_pass_two_rejected_sorryAx",
    "spec": {
      "sourceReject": [
        2,
        5
      ]
    },
    "expected": {
      "status": "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",
      "count": 4,
      "types": 14,
      "audits": 13,
      "complete": true
    }
  },
  {
    "name": "type_rejection_blocks_dependents",
    "spec": {
      "typeReject": [
        3
      ]
    },
    "expected": {
      "status": "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",
      "count": 3,
      "types": 11,
      "audits": 10,
      "complete": true
    }
  },
  {
    "name": "partial_source_process_preserves_prior_pass",
    "spec": {
      "partialAt": 1
    },
    "expected": {
      "status": "VERIFIED_INCOMPLETE_NATIVE_OUTPUT",
      "count": 1,
      "types": 2,
      "audits": 2,
      "complete": false
    }
  },
  {
    "name": "corrupt_object_clears_all_admissions",
    "spec": {
      "corruptObject": true
    },
    "expected": {
      "status": "INVALID_EVIDENCE",
      "count": 0,
      "types": 0,
      "audits": 0,
      "complete": false
    }
  },
  {
    "name": "preentry_failure_is_not_a_partition",
    "spec": {
      "preEntry": true
    },
    "expected": {
      "status": "VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY",
      "count": 0,
      "types": 0,
      "audits": 0,
      "complete": false
    }
  },
  {
    "name": "repinned_restoration_scope_change_rejected",
    "spec": {
      "tamperRestore": true
    },
    "expected": {
      "status": "INVALID_EVIDENCE",
      "count": 0,
      "types": 0,
      "audits": 0,
      "complete": true
    }
  }
];
 const rows=[];
 for(const c of cases){
   const f=factory(materials,c.spec);const r=await observer(materials.planRaw,f.input,f.readMember);
   const got={status:r.status,count:r.admitted_source_count,types:r.admitted_full_types,audits:r.admitted_ordered_audits,complete:r.complete_batch};
   const pass=F.equal(got,c.expected)&&f.getReads()===f.memberCount;
   rows.push({name:c.name,pass,expected:c.expected,actual:got,comparisons:r.comparisons,all_current_members_read:r.all_current_members_read,read_count:f.getReads(),member_count:f.memberCount,findings:r.findings,dispositions:r.source_dispositions.map(x=>({index:x.index,status:x.status}))});
 }
 return{schema:"P196_FINITE196_NATIVE1_OBSERVER_SYNTHETIC_RESULTS_V1",synthetic_only:true,observer:F.textPin(observerSource),fixture:F.textPin(fixtureSource),cases:rows.length,passed:rows.filter(r=>r.pass).length,records:rows,actual_observer_invocations:0,native_invocations:0,endpoint_requests:0};
}