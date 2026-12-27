function(S,F,H,U) {
  const {clone,need,check,json}=U;
  const initial=clone(S.coverage),failed=initial.inherited_content_origin_labels.filter(x=>!x.pass);
  need(failed.length===4,"Only four failed historical-origin classifications");
  const corrected=[];
  for(const prior of failed){
    const path="history/accepted_native_finite_label_operations/"+prior.historical_origin_package_path;
    const observed=S.mapping[path],expected=prior.expected,transport=S.mapping[prior.effective_current_transport];
    const ok=[observed,transport].every(x=>x&&x.bytes===expected.bytes&&x.sha256===expected.sha256&&x.git_blob===expected.git_blob);
    check("corrected_historical_donor_origin_"+prior.expected.git_blob,ok,
      {previous_attempted_alias:prior.exact_history_alias,existing_exact_alias:path,expected,observed,transport,source_changes:0});
    corrected.push({...prior,exact_history_alias:path,actual:observed,pass:ok,
      origin_generation:"Accepted NativeFiniteLabel donor history, retained byte-for-byte inside the accepted FiniteTrace baseline"});
  }
  const byGit=new Map(corrected.map(x=>[x.expected.git_blob,x]));
  S.coverage.inherited_content_origin_labels=S.coverage.inherited_content_origin_labels.map(x=>byGit.get(x.expected.git_blob)??x);
  const resolution={schema:"p196-seeded-edge-trace-historical-origin-classification-resolution-v1",
    original_comparison:"new_overwritten_donor_origin_labels_have_exact_history_and_checkout_aliases",
    original_failure_retained:true,concrete_cause:"Four immutable content locators describe the earlier NativeFiniteLabel donor, not the immediate FiniteTrace donor. Their exact earlier history aliases already existed.",
    changed_source_files:[],new_aliases:[],corrected_records:corrected,unchanged_four_successful_origin_records_not_recompared:true,
    other_44_stage_E_passes_not_replayed:true,programs_and_all_dependency_pins_unchanged:true,subject_calls:0};
  S.origin_resolution_pin=json("metadata/seeded_historical_origin_resolution.json",resolution);
  S.coverage_pin=json("metadata/seeded_consumer_path_coverage.json",S.coverage);
  check("new_historical_origin_coverage_complete_after_only_four_selector_corrections",
    S.coverage.inherited_content_origin_labels.every(x=>x.pass),
    {corrected_records:4,retained_prior_successes:4,coverage:S.coverage_pin,source_changes:0});
  S.resolved_failures=[...(S.resolved_failures??[]),{id:resolution.original_comparison,
    resolution:S.origin_resolution_pin,resolved_by:corrected.map(x=>"corrected_historical_donor_origin_"+x.expected.git_blob),
    source_changes:0}];
  const unresolved=S.checks.filter(x=>!x.pass&&!S.resolved_failures.some(r=>r.id===x.id));
  S.preparation_complete=unresolved.length===0;
  S.completed_stages.push("E1_ONLY_FOUR_FAILED_HISTORICAL_ORIGIN_SELECTORS_RESOLVED");
  return {current_passes:S.checks.filter(x=>x.pass).length,retained_resolved_failures:S.resolved_failures.length,
    unresolved_failures:unresolved,source_changes:0,current_coverage:S.coverage_pin,resolution:S.origin_resolution_pin};
}
