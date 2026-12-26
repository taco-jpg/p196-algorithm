{
  "schema": "p196-immediate-fourteen-incoming-source-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "result": "The retained immediate-sG14 actual branch necessarily has a SAME nongrowing t-to-s predecessor with T=S, t0=7, carry t1=0 and carry t(T-1)=0.",
  "scope": {
    "generic_full_arguments": 9,
    "actual_full_arguments": 12,
    "original_actual_parent_bindings": 83,
    "added_guarded_fields": 5,
    "original_input_header_unchanged": true,
    "complete_parent_result_retained": true,
    "guard": [
      "carry b B = 0",
      "p 1 = 9",
      "carry s S = 1"
    ],
    "new_age_assumptions": 0,
    "new_width_assumptions": 0,
    "new_ancestor_existence_assumptions": 0
  },
  "proof": {
    "generic_growth_case": "The accepted outer-overflow and column equations give 14=output t0+1. The public output_bounded theorem gives output t0<=9, a contradiction.",
    "generic_nongrowth_case": "The public nongrowth_outer_info supplies a zero high quotient, hence t0+carry t(T-1)<10. Both remainders become their arguments. Then 14=2*t0+carry t(T-1), with the carry bounded by1, fixes t0=7 and reflected carry0. The low carry equation fixes carry t1=0. Existing nextWidth gives T=S.",
    "small_widths": "No lower width beyond the two Admissible hypotheses is added. The proof uses the positive width supplied by Admissible; inconsistent one-column cases are harmless and no interior-index theorem is used.",
    "actual_attachment": "One call obtains all 83 original bindings. The existing OuterFiveIncomingGrowthCases uses the same t,s,T,S and full t-to-s join. Under sG, its two nongrowing-s alternatives contradict the guard; the immediate alternative supplies s0=14 to the generic theorem.",
    "tuple_count": "49 existing outer bindings plus34 existing inner bindings; all83 are returned unchanged, then the new guarded field is appended.",
    "source_reuse": "Only ordinary public accepted column helpers are used. The original canonical-history construction and its proofs are called once rather than copied."
  },
  "boundaries": {
    "immediate_sG14_branch_excluded": false,
    "arbitrary_control_promoted_to_actual196": false,
    "fixed_word_incoming_obstruction_generalized": false,
    "further_incoming_search": false,
    "old_source_changed": false
  },
  "dependencies": {
    "public_column_helper": {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
      "source": "5eb75bbe2670f295cb76794dee91ab509b3e4e88",
      "accepted_original_run": 51867597104
    },
    "actual_parent": {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport",
      "source": "cb8d823a65bccd3d6668d604b71ee0d2e8c24780",
      "status": "source_reviewed_native_pending",
      "reviewed_index": "dfff28c88d9a98f3e0bd125b337105d73bc5a312"
    },
    "exact_branch_definition": {
      "source": "76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0",
      "name": "OuterFiveIncomingGrowthCases"
    }
  },
  "author_checks": 28,
  "bounded_scalar_inputs": 38,
  "scalar_checks_are_not_Lean_acceptance": true,
  "actions": {
    "native": 0,
    "controller": 0,
    "ref": 0,
    "provider_log": 0,
    "payload": 0,
    "graph_census": 0
  }
}
