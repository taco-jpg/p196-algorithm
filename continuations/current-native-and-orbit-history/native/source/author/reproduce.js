"use strict";
/* Pure SOURCE reproduction; exact original data supplied by the reviewer. */
return function reproduce(H,inputs,preparerRaw,builderRaw,checkerRaw){
 const native=new Function(preparerRaw)()(H).bind(inputs.native);
 const completed=new Function(builderRaw)()(H,inputs.native.predecessor_source_utf8,native,{
  native_preparation_helper:H.pin(preparerRaw),DATA_selection:native.input_selection,
  DATA_reviews:native.data_evidence,donor_input_bundle:inputs.donor_bundle_identity
 });
 const prior=JSON.parse(inputs.native.current_binding_utf8);
 const checks=new Function(checkerRaw)()(H,inputs.native.predecessor_source_utf8,native,completed,{
  selection:inputs.native.selection,root:inputs.native.root_data_adoption,
  peer:inputs.native.independent_data_review,prior_execution:prior.compiler_policy_execution
 });
 return {native,completed,checks};
};