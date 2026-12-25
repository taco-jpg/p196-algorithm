{
  "schema": "p196-residual110-author-review-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenResidualHistoryControl",
  "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenResidualHistoryControl.nine_fifteen_residual_history_control",
  "source": {
    "git_blob": "633b1cb66ab47603dcf415a8481e11daf47103f4",
    "utf8_bytes": 22541,
    "split_lines": 538,
    "exact_readback": true
  },
  "api": "c2f01aa902ffc4f0aca11dac74be26640ad5290a",
  "audit": "e78e7b64a407198d098a4643f6bccb46c2d30daf",
  "author_check_count": 47,
  "all_author_checks_pass": true,
  "checks": [
    {
      "id": "literal_row_indices",
      "pass": true
    },
    {
      "id": "literal_digit_indices",
      "pass": true
    },
    {
      "id": "literal_number_indices",
      "pass": true
    },
    {
      "id": "literal_rows_match_frozen_data",
      "pass": true
    },
    {
      "id": "literal_numbers_match_frozen_data",
      "pass": true
    },
    {
      "id": "widths_match",
      "pass": true
    },
    {
      "id": "clocks_match",
      "pass": true
    },
    {
      "id": "seed_matches",
      "pass": true
    },
    {
      "id": "all_ten_canonical_digits",
      "pass": true
    },
    {
      "id": "all_ten_pair_representations",
      "pass": true
    },
    {
      "id": "all_ten_admissibility_shapes",
      "pass": true
    },
    {
      "id": "all_actual_carry_cuts_are_bits",
      "pass": true
    },
    {
      "id": "all_nine_physical_joins",
      "pass": true
    },
    {
      "id": "all_nine_numeric_steps",
      "pass": true
    },
    {
      "id": "all_nine_pair_value_identities",
      "pass": true
    },
    {
      "id": "all_ten_mod11",
      "pass": true
    },
    {
      "id": "all_ten_mod3_nonzero",
      "pass": true
    },
    {
      "id": "all_ten_seed_orbit_values",
      "pass": true
    },
    {
      "id": "q_a_b_heads",
      "pass": true
    },
    {
      "id": "p_head_and_actual_cuts",
      "pass": true
    },
    {
      "id": "target_9910",
      "pass": true
    },
    {
      "id": "target_nine_strip_3_to_16",
      "pass": true
    },
    {
      "id": "target_residual110_tail",
      "pass": true
    },
    {
      "id": "later_marker_and_collar",
      "pass": true
    },
    {
      "id": "later_central_coefficients",
      "pass": true
    },
    {
      "id": "last_row_all_coefficients_small",
      "pass": true
    },
    {
      "id": "nested_tail_three_nongrowth_edges",
      "pass": true
    },
    {
      "id": "foundation_only_import",
      "pass": true
    },
    {
      "id": "template_options_exact",
      "pass": true
    },
    {
      "id": "ordinary_checked_finite_lemmas",
      "pass": true
    },
    {
      "id": "no_new_axiom_or_elab_declaration",
      "pass": true
    },
    {
      "id": "finite_domains",
      "pass": true
    },
    {
      "id": "finite_domains_both",
      "pass": true
    },
    {
      "id": "template_exact_finite_edge",
      "pass": true
    },
    {
      "id": "template_exact_add_pair_congr",
      "pass": true
    },
    {
      "id": "template_exact_transfer_edge",
      "pass": true
    },
    {
      "id": "complete_public_header_exact",
      "pass": true
    },
    {
      "id": "closed_zero_argument_header",
      "pass": true
    },
    {
      "id": "full_88_field_count",
      "pass": true
    },
    {
      "id": "field_ordinals_complete",
      "pass": true
    },
    {
      "id": "every_field_literal_in_header",
      "pass": true
    },
    {
      "id": "every_field_constructor_exact",
      "pass": true
    },
    {
      "id": "full_audit_example_type",
      "pass": true
    },
    {
      "id": "full_audit_unspecialized_check",
      "pass": true
    },
    {
      "id": "one_source_endpoint_audit",
      "pass": true
    },
    {
      "id": "actual196_not_asserted",
      "pass": true
    },
    {
      "id": "all_required_geometry_facts",
      "pass": true
    }
  ],
  "mechanical": "2756a81532ef7a5d2506ba3b0594f16f2e8c0322",
  "verification_code": "7b4da9eac39dc233913acbae040afbd7cd1182a7",
  "complete_creation_record": "c60d96bc62b684b0aa380ce0ab1f237c85ca2116",
  "source_locations": {
    "definitions": 22,
    "finite_checks": 70,
    "canonical_bridge": 159,
    "representation_bridge": 165,
    "admissibility_bridge": 171,
    "finite_edge": 180,
    "physical_edges": 190,
    "numeric_steps": 197,
    "seed_orbit": 203,
    "transfer_edge": 221,
    "full_public_theorem": 252,
    "nested_tail_proof": 431,
    "full_constructor": 446,
    "source_axiom_audit": 535
  },
  "manual_source_findings": [
    "Canonical rows use the accepted template's four-field Canonical constructor, with literal bounded cells and scalar value/leading checks.",
    "Admissibility is derived through NormalizationBridge.canonical_admissible and admissible_congr on the complete finite pair representation.",
    "Each of nine physical joins is exposed through the byte-exact finite_edge helper; List.all is converted only on the stated finite width.",
    "Numeric steps use step_eq_word_value and checked_values; the pair-row value is the next numeral.",
    "The seed-orbit induction includes exactly t<10 and derives t<9 in each successor step.",
    "The transfer helper and add_pair_congr are exact accepted1e03 text. The proof transfers only finite prefixes, preserving the actual terminal carry and reflected output indices.",
    "The five actual later-row transports use widths 48->49, 49->50, 50->50, 50->50, 50->50 and clocks 1,1,0,0,0.",
    "All ten canonical/divisibility clauses and all nine numeric/physical edges are retained as quantified public fields, not only existential summaries.",
    "The p-row actual low cuts are 0,0,1,1 and its high cuts are 1,1,0,0. Its fourth coefficient is9.",
    "The target's full nine strip ends at j17; the seven-entry residual tail is exactly4,17,16,5,9,13,2.",
    "The nested tail proof uses actual widths from hTG/hGE, then actual three zero-terminal transports and all-small final row.",
    "The final constructor has88 literal entries, with exact field-to-proof mapping preserved in the creation and mechanical records."
  ],
  "authority": {
    "direct_import": "P196.Foundations.LychrelDigitSums",
    "accepted_source": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "template": "1e03ee21a779074500e8306462c797a8c8b69c81"
  },
  "scope": {
    "explicit_arguments": 0,
    "top_level_fields": 88,
    "canonical_values": 10,
    "numeric_steps": 9,
    "physical_joins": 9,
    "seed": "23411255596686692036571407463029557559444211331",
    "actual196_occurrence_claim": false
  },
  "actions": {
    "native": 0,
    "accepted_proof_reexecution": 0,
    "inverse_or_state_enumeration": 0,
    "ref_mutation": 0,
    "controller_mutation": 0
  },
  "limitations": [
    "Lean elaboration, kernel replay, axiom audit, and runtime remain untested for this new module.",
    "The result describes the explicit seed. It supplies no occurrence in the orbit of196 and no full first-hit F8 hypothesis."
  ]
}
