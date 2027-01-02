function checkMixedBudgetNegatives(base, checker, identityOf, exactMetadataDelta) {
  const clone=x=>JSON.parse(JSON.stringify(x)), results=[];
  const mutations=[
    ["old_target_reserve",x=>{x.budget.wall_entry_reserve.target_reserve_seconds=5260;}],
    ["missing_guard_slot",x=>{x.budget.wall_entry_reserve.continuation_guard_count=2;}],
    ["guard_reserve_reduced",x=>{x.budget.wall_entry_reserve.reserve_per_continuation_guard_seconds=60;}],
    ["inherited_metadata_reused",x=>{x.budget.wall_entry_reserve.original_metadata_reserve_seconds=60;}],
    ["actual_guard_cap_raised",x=>{x.budget.wall_entry_reserve.actual_continuation_guard_limit_seconds=120;}],
    ["final_reserve_reduced",x=>{x.budget.wall_entry_reserve.final_reserve_seconds=900;}],
    ["old_entry_cutoff_retained",x=>{x.budget.wall_entry_reserve.entry_cutoff_seconds_from_job_start=13530;}],
    ["missing360_annotation",x=>{x.budget.wall_entry_reserve.earlier_cutoff_seconds=0;}],
    ["cohort_extended",x=>{x.manifest.cohort_budget_seconds=20160;}],
    ["job_extended",x=>{x.manifest.job_timeout_seconds=21960;}],
    ["live_policy_cap_raised",x=>{x.manifest.zero_entry_continuation_policy.per_native_guard_metadata_seconds=120;}],
    ["source_catalog_substituted",x=>{x.manifest.source_catalog.git_blob="0000000000000000000000000000000000000000";}]
  ];
  for(const [name,mutate]of mutations){
    const test=clone(base);
    const x={budget:JSON.parse(test.budget.text),manifest:JSON.parse(test.manifest.text),protocol:JSON.parse(test.protocol.text)};
    mutate(x);
    test.budget.text=JSON.stringify(x.budget,null,2)+"\n";test.budget.identity=identityOf(test.budget.text);
    x.manifest.review_evidence.static_budget=test.budget.identity;
    test.manifest.text=JSON.stringify(x.manifest,null,2)+"\n";test.manifest.identity=identityOf(test.manifest.text);
    x.protocol.prepared_manifest=test.manifest.identity;x.protocol.bounds=test.budget.identity;
    test.protocol.text=JSON.stringify(x.protocol,null,2)+"\n";test.protocol.identity=identityOf(test.protocol.text);
    const deltas=[exactMetadataDelta(test.old_budget,test.budget,"budget"),exactMetadataDelta(test.old_manifest,test.manifest,"prepared_manifest"),exactMetadataDelta(test.old_protocol,test.protocol,"protocol")];
    test.metadata_delta.text=JSON.stringify({schema:"P196_STAGE33_MIXED23_BUDGET_METADATA_DELTAS_V1",deltas},null,2)+"\n";
    test.metadata_delta.identity=identityOf(test.metadata_delta.text);
    const r=checker(test,identityOf,exactMetadataDelta);
    results.push({name,rejected:r.failed.length>0,failure_names:r.failed.map(y=>y.topic+"/"+y.name)});
  }
  return {schema:"P196_STAGE33_MIXED23_BUDGET_TYPED_NEGATIVES_V1",count:results.length,all_rejected:results.every(x=>x.rejected),results,qualification:"Pure input mutations; all derivative hashes and metadata deltas rebound before checking. No controller/native action."};
}