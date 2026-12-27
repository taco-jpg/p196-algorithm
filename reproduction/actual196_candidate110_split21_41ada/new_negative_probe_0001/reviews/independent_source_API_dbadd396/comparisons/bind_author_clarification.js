function bindAuthorClarification(c, inputs, retainedResult) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(id,pass,actual,expected)=>checks.push({id,pass:pass===true,actual,expected});
  for(const [field,key] of [["probe_source","probe_source"],["base_corpus","base_corpus"],["native_literals","native_literals"],["old_probes","old_probe"],["literal_data","literal_data"],["negative_source_manifest","old_source_manifest"]]){
    const p=inputs[key],q=c[field];
    add("clarification.pin."+field,q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256,{git_blob:q.git_blob,bytes:q.bytes,sha256:q.sha256},p);
  }
  add("clarification.base_commit",c.base_corpus.commit==="1323c0436ceefaf91857699372a678d85a67808e",c.base_corpus.commit,"1323c0436ceefaf91857699372a678d85a67808e");
  add("clarification.base_path",c.base_corpus.path==="reproduction/actual196_candidate110_split21_41ada/concrete_search_checkpoint_0001/input/finite_corpus_0004.json",c.base_corpus.path,"reproduction/actual196_candidate110_split21_41ada/concrete_search_checkpoint_0001/input/finite_corpus_0004.json");
  add("clarification.base_counts",c.base_corpus.negative_words===229&&c.base_corpus.physical_edges===152,{negatives:c.base_corpus.negative_words,edges:c.base_corpus.physical_edges},{negatives:229,edges:152});
  add("clarification.native_edge_count",c.native_literals.physical_edges===877,c.native_literals.physical_edges,877);
  add("clarification.old_probe_count",c.old_probes.traces===3&&c.old_probes.adjacent_edges===41,{traces:c.old_probes.traces,edges:c.old_probes.adjacent_edges},{traces:3,edges:41});
  add("clarification.negative_sources",c.negative_source_manifest.count===69,c.negative_source_manifest.count,69);
  add("clarification.old_union",c.physical_union.count===retainedResult.counts.old_union,c.physical_union.count,retainedResult.counts.old_union);
  add("clarification.exclusion",c.excluded_words.count===retainedResult.counts.old_literal_exclusion,c.excluded_words.count,retainedResult.counts.old_literal_exclusion);
  add("clarification.later_corpus_unused",c.later_merged_training_corpus_used_for_this_probe===false,c.later_merged_training_corpus_used_for_this_probe,false);
  add("clarification.source_result_unchanged",c.original_source_and_result_unchanged===true,c.original_source_and_result_unchanged,true);
  add("clarification.no_subject_replay",eq(c.old_calls,{probe:0,physical_step:0,proof:0,compiler:0}),c.old_calls,{probe:0,physical_step:0,proof:0,compiler:0});
  add("clarification.path_history_retained",c.history.prior_clarification_commit==="8ed65eb2e76fc761df7f32b215ac7f9d578b92f5"&&c.history.prior_clarification_git==="fc4d1c227e2ec8a1328bfa094233790c0e60bd27",c.history,"exact prior locator retained");
  return {schema:"new-negative-author-clarification-binding-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,retained_source_comparisons:419,replayed_source_comparisons:0,physical_predicate_evaluations:0};
}
