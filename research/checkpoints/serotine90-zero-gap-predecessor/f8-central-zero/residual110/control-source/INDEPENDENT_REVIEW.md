{
  "schema": "p196-residual-history-control-independent-source-review-v1",
  "reviewer": "/root/zero_gap_review",
  "verdict": "PASS_SOURCE_API",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "source": {
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenResidualHistoryControl",
    "blob": "633b1cb66ab47603dcf415a8481e11daf47103f4",
    "utf8_bytes": 22541,
    "endpoint": "nine_fifteen_residual_history_control",
    "explicit_arguments": 0,
    "top_level_conjuncts": 88,
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ]
  },
  "inputs": {
    "author_index": "4104dadc4f68f2d77d91c8f7bf1ddc5a95d35902",
    "api": "c2f01aa902ffc4f0aca11dac74be26640ad5290a",
    "audit": "e78e7b64a407198d098a4643f6bccb46c2d30daf",
    "creation": "c60d96bc62b684b0aa380ce0ab1f237c85ca2116",
    "author47": "f4b7732b4831114a70bd8bd1666f98869621f5d9",
    "independent_numeric23": "dc958ad1b8063999638c58026346c8060ca3e48f",
    "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "accepted_finite_template": "1e03ee21a779074500e8306462c797a8c8b69c81"
  },
  "independent_checks": {
    "count": 38,
    "all_pass": true,
    "mechanical": "e1d8e5c2c3ed96ccc8f88120061d5ee1d78c6265",
    "reproducible_fixed_arithmetic": "691f8083cf0a2df84c42b6789503d9936ecac4df",
    "full_creation_pairs": 4,
    "full_canonical_values": 10,
    "canonical_columns": 486,
    "numeric_steps": 9,
    "full_physical_joins": 9,
    "joined_columns": 439,
    "full_conjunct_evaluations": 88,
    "constructor_entries": 88,
    "ordinary_kernel_certificates": 11
  },
  "findings": [
    "The full closed public statement, API and imported audit agree. All ten finite canonical representations and all nine physical/numeric edges remain quantified in the result.",
    "Every source digit and pair column agrees with an independent BigInt reverse-add reconstruction from the stated seed. All88 public conjuncts evaluate true on those exact arrays.",
    "The numeric proof uses the accepted step_eq_word_value bridge and checked pair-row values; it does not compute a huge reverseFuel certificate in the public proof.",
    "The finite orbit induction is correctly bounded by t<10 and uses the nine step identities only at t<9.",
    "The three reusable finite-transfer helpers are byte-identical to accepted1e03. The five later transfers preserve full finite joins and actual carry/width equations without assuming equal infinite tails.",
    "The current p prefix is4/9/15/9, with low cuts0/0/1/1 and high cuts1/1/0/0. The target has the full nine strip and tail4/17/16/5/9/13/2 atj17.",
    "The complete nested tail sets X=49 and N=50 from actual width equations, retains e/h/k zero clocks, the full final small row, e18=8, all19≤i<24 nines and e24=10.",
    "All ten exact canonical values are divisible by11 and are nonmultiples of3. The seed orbit is separate from the196 orbit.",
    "No rejected elaborator adapter, proof hole, new axiom, native_decide or unsafe command occurs. The result still requires first native compilation and the normal official replay/audit."
  ],
  "required_scope_correction": {
    "source_unchanged": true,
    "control_row_a": "controlRow 1",
    "actual_a_head": [
      6,
      12,
      14,
      4
    ],
    "actual_a_output_head": [
      13,
      5,
      9,
      9
    ],
    "p_fourth": 9,
    "accepted_boundary_source": "a8b0b7ab495eb75024851c047ff50c5e04096d9b",
    "accepted_endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
    "consequence": "If this row a had an actual196 canonical representation, its complete output prefix would invoke the accepted theorem and force a3=9, contradicting the explicit a3=4. The control is therefore excluded by stronger actual196 ancestry despite p3=9.",
    "permitted_interpretation": "A valid fixed finite physical/canonical history for the stated residual tail.",
    "excluded_interpretations": [
      "An actual196 occurrence witness",
      "A control compatible with the stronger accepted actual196 ancestry",
      "A first-hit F8 witness",
      "A proof that the original196 residual branch is feasible"
    ]
  },
  "no_correction_to_source": true,
  "actions": {
    "native": 0,
    "accepted_proof_execution": 0,
    "source_edit": 0,
    "controller_edit": 0,
    "provider_logs": 0,
    "artifact_payloads": 0,
    "refs": 0,
    "new_census": 0
  }
}
