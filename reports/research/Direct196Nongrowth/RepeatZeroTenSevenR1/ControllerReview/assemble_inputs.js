function assembleIndependentTenSevenReviewInput(proposalRaw,extrasRaw){
 const p=JSON.parse(proposalRaw),e=JSON.parse(extrasRaw);
 return {proposal_raw:proposalRaw,external_raw:e.external_raw,old_source_bodies:e.old_source_bodies,
  prefix_source_bodies:p.offline_data_original_prefix_sources,whole_blob_was_fetched:false,
  transfer_reconstruction:e.proposal_pin,transfer_part_count:6,transfer_pin:e.proposal_transfer,
  ast_report_raw:e.ast_report_raw,ast_program_raw:e.ast_program_raw,harness_history:e.harness_history};
}
function assembleIndependentTenSevenASTInput(proposalRaw){
 const p=JSON.parse(proposalRaw);let original=p.files["source_authority_binding.py"];
 for(const r of p.source_adapter_recipes.slice().reverse())original=original.split(r.new).join(r.old);
 const value={schema:"p196-support-ten-seven-controller-ast-input-v1",
 current:Object.fromEntries(Object.entries(p.files).filter(([k])=>k.endsWith(".py"))),
 baseline:Object.fromEntries(Object.entries(p.derivation_baseline_files).filter(([k])=>k.endsWith(".py"))),
 original_source_adapter:original,control_raw:p.prepared_control_raw,control_pin:p.prepared_control_pin,expected_scope:p.scope};
 return JSON.stringify(value,null,2)+"\n";
}
