function resolvePoolTransportMetadataAssumption(input,describe){
 const out=[];const check=(id,observed,expected)=>out.push({id,observed,expected,pass:JSON.stringify(observed)===JSON.stringify(expected)});
 const inventory=JSON.parse(input.inventory_raw),names=inventory.modules.map(x=>x.module);
 const stale='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause';
 const actual='P196.Agent107FoldedTransducer.Agent107TransducerNumeric';
 const result=JSON.parse(input.initial_result_raw);
 check('correction/unchanged_inventory_pin',describe(input.inventory_raw),input.inventory_pin);
 check('correction/all_original_rows_preserved',names.length,32);
 check('correction/stale_literal_was_not_transitive',names.includes(stale),false);
 check('correction/actual_numeric_row_preserved',names.filter(x=>x===actual).length,1);
 const graphRecord=result.checks.find(x=>x.id==='transitive/reachable_single_lookup');
 check('correction/exact_graph_comparison_retained',graphRecord.pass,true);
 check('correction/numeric_in_retained_reachable_set',graphRecord.observed.includes(actual),true);
 check('correction/only_two_metadata_assumptions_failed',result.checks.filter(x=>!x.pass).map(x=>x.id),['transitive/numeric','transitive/numeric_reachable']);
 check('correction/retained_pass_records',result.checks.filter(x=>x.pass).length,260);
 check('correction/stale_guard_record_remains_original',JSON.parse(input.finding_raw).guard_literal[1],stale);
 check('correction/current_delta_truth',input.delta.transitive_numeric_module,actual);
 check('correction/current_delta_stale_absence',input.delta.stale_direct_import_was_in_original_inventory,false);
 check('correction/current_subject_pin',describe(input.coordinator_raw),input.coordinator_pin);
 return {schema:'p196-pooltransport-direct-import-metadata-assumption-resolution-v1',status:out.every(x=>x.pass)?'PASS_NEW_METADATA_SELECTOR_CORRECTION_ONLY':'FAIL_NEW_METADATA_SELECTOR_CORRECTION',checks_total:out.length,checks_pass:out.filter(x=>x.pass).length,all_checks_pass:out.every(x=>x.pass),checks:out,reason:'The stale donor ProfileCompactNumericClause direct import was never one of the 32 current transitive rows. Agent107TransducerNumeric remains in the exact unchanged graph.',prior_passing_comparisons_reexecuted:0,old_validator_replays:0,subject_calls:0,compiler_calls:0,decoder_invocations:0,proof_calls:0,original_intake_calls:0,source_only:true,execution_authorized:false};
}
