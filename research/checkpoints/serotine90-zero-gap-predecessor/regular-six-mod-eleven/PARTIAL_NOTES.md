{
  "status": "UNCOMPILED_SUBSTANTIVE_PARTIAL",
  "source": "7d479667da5765731efff74b5e20bfa82fcabcb7",
  "scope": "Foundation-only complete regular-r6 value-mod11 consequence; no history/invariant wrapper.",
  "fixed_public_plan": "One endpoint with actual five carry ports: even j selects(1,0,1,0,1), odd j selects(0,1,0,1,0), under complete source value%11=0.",
  "source_plan": "ZeroGapRegularSixModEleven",
  "exact_general_api": "AstraModular.orbit_mod11_eq_zero_of_six_le (n k : Nat) (hn : 0 < n) (hk : 6 ≤ k) : orbit n k % 11 = 0",
  "api_source": "8a865176625283648a8a20dd2411ed77670eb0a2",
  "reused_accepted_arithmetic": [
    "DecimalDigits.value",
    "DecimalDigits.value_shift",
    "AstraModular.ten_pow_mod99"
  ],
  "current_complete_helpers": [
    "ten_power_mod_eleven",
    "add_multiple_eleven",
    "linear_mod_eleven_congr",
    "odd_outer_pair_mod_eleven",
    "core_thirteen_mod_eleven",
    "nine_shell_involution",
    "prefix_eighteen_zero_identity",
    "neutral_core_mod_eleven"
  ],
  "core_closed_arithmetic": {
    "constant": "14341856581444",
    "coefficients": {
      "A": "900000000090",
      "B": "90000000900",
      "D": "9000009000",
      "E": "900090000",
      "F": "90900000"
    },
    "quotient_coefficients": {
      "constant": "1303805143767",
      "A": "81818181826",
      "B": "8181818263",
      "D": "818182636",
      "E": "81826363",
      "F": "8263636"
    },
    "constantResidue": "7",
    "closedCoefficientArithmeticOnly": true
  },
  "mathematics": [
    "The symmetric thirteen-coefficient core has residue R=7+4*(A+D+F)+7*(B+E) modulo11.",
    "Each paired neutral9 shell maps residue x to18+10*x modulo11; applying that map twice is the identity.",
    "The actual outer0 pair followed by the actual outer18 pair maps the inner residue to3+x modulo11.",
    "The number of neutral shells is j-2, with the same parity as j.",
    "Writing P=A+D+F and Q=B+E gives residue(10+4P+7Q)%11 for even j, or(3+7P+4Q)%11 for odd j.",
    "Since0<=P<=3 and0<=Q<=2, a zero residue forces P3/Q0 in the even case or P0/Q2 in the odd case. No mask census or additional inverse hypothesis is needed."
  ],
  "remaining": "Append the complete outer-prefix transport, narrow scalar mask lemmas 和 one literal-carry public endpoint.",
  "bounded_prior_lookup": {
    "queries": [
      "regular_six mod11",
      "SixPrecursor mod11",
      "RegularElevenPrecursor parity"
    ],
    "exact_match_found": false,
    "limitation": "Targeted code lookup only, not a global novelty claim."
  },
  "actions": {
    "native": 0,
    "refs": 0,
    "inverse_experiments": 0,
    "artifact_payloads": 0
  }
}
