"use strict";
return function assemble(A,H) {
 if(typeof A.helper!=="string"||!A.helper.includes("private theorem closedChain_actual196"))throw Error("complete private helper missing");
 const source=A.header+A.helper+"\n"+A.arrays+A.certificates+A.main+
   "\nend Direct196Overflow.BFourFourteenFourteenElevenLateExcluded\n";
 const P=JSON.parse(A.planDraft);
 P.status="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_PEER";
 P.targets[0].source=H.pin(source);
 P.private_helper_authorship={
   author:"/root/lean_environment/retained169_scope_check",
   selected_fragment:H.pin(A.helper),
   original_helper_packet:A.helperPacket,
   qualification:"The helper author is not treated as its independent reviewer. The bounded physical coupling peer is separate from helper authorship."
 };
 P.reused_computations={
  original_families:"3decbcf13d67e4ed86f73bdc5583b2c70806c793",
  original_bounded_exploration:"db316ce568067f81ac00943816f218c7903124d7",
  depth12_cut_projection:"d0e3cb3e2b3bea63fd394612cc8a47d1e1335743",
  filtered_continuation:"e3b3c2ddfcd4d3afe320acfcd0f3317cd3d7d6ad",
  literal_saved_union:"744f597d2c28d80406d411e89a851019e21a0090",
  layers:31,initial_words:220,final_words:0,retained_words:4987,
  new_inverse_evaluations_during_source_assembly:0
 };
 const plan=JSON.stringify(P,null,2)+"\n";
 const inputs={
  schema:"p196.010011.actual-author-check-inputs.v1",
  source,audit:A.audit,imported:A.imported,plan,
  late_plan:A.latePlan,selected_parent_plan:A.selectedParentPlan,
  prior_complete_inputs:A.priorCompleteInputs,
  surviving_source:A.survivingSource,surviving_receipt:A.survivingReceipt,
  late_source:A.lateSource,whole_union:A.wholeUnion,
  public_header:A.publicHeader,header_fragment:A.header,
  helper_fragment:A.helper,main_fragment:A.main,
  cert_fragment:A.certificates,array_fragment:A.arrays,
  coupling_peer_map:A.couplingPeerMap,
  qualification:"Complete read-only source, metadata, literal arrays and original API inputs. Old complete inputs are a retained source-body collection only; their unrelated target is not imported. No Lean, native, object or accepted-proof replay."
 };
 return{source,plan,inputs,source_pin:H.pin(source),plan_pin:H.pin(plan)};
};
