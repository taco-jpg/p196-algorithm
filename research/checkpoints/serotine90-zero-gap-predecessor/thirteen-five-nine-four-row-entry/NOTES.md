{
  "schema": "p196-thirteen-five-nine-four-row-entry-notes-v1",
  "status": "COMPLETE_SOURCE_ONLY_NATIVE_PENDING",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
  "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine",
  "source": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
  "api": "834488f2e6a879d8fbe554f54839e5d67a3263de",
  "audit": "ca25cccc56a46606754d8a5fb9b1bc30f66d72d9",
  "author_checks": "7bc7be9a8c4ef8b320a19e91a3ba78c627a51ff7",
  "purpose": "Remove only the q-clock hypothesis from the existing complete four-row ancestry input by composing the complementary incoming-clock cases.",
  "exact_public_arguments": [
    "r",
    "h",
    "q",
    "a",
    "R",
    "H",
    "Q",
    "A",
    "hr",
    "hh",
    "hq",
    "ha",
    "hA",
    "hwRH",
    "hrh",
    "hwHQ",
    "hhq",
    "hwQA",
    "hqa",
    "h0",
    "h1",
    "h2",
    "h3"
  ],
  "explicit_argument_count": 23,
  "top_level_result_fields": [
    "ThirteenFiveNinePredecessorEntry a A",
    "nextColumns a A 3 = 9",
    "a 3 = 9",
    "carry a 4 = 1",
    "carry a (A-4) = 0"
  ],
  "argument_derivation": {
    "parent_source": "fd2e63b2c6d03794907a079d84acdbf106d2a542",
    "parent_endpoint": "thirteen_five_nine_nongrowth_ancestry_entry",
    "parent_explicit_arguments": 24,
    "removed_argument": "hqNG : carry q Q = 0",
    "other_input_bytes": "Literal equality; all four admissibilities, all widths, A≥5, all three nextWidth equalities, all three finite SAME joins 和 output13/5/9/(9or14) remain."
  },
  "proof": [
    {
      "step": 1,
      "call": "thirteen_five_nine_incoming_clock_split q a Q A hq ha hA hwQA hqa h0 h1 h2 h3",
      "source": "8f919610d625deb9800770b69d9870c3282e8642",
      "result": "Retain the full ThirteenFiveNinePredecessorEntry a A, then split its incoming-clock disjunction."
    },
    {
      "step": 2,
      "case": "carry q Q = 0",
      "call": "thirteen_five_nine_nongrowth_ancestry_entry r h q a R H Q A hr hh hq ha hA hwRH hrh hwHQ hhq hwQA hqa hqNG h0 h1 h2 h3",
      "source": "fd2e63b2c6d03794907a079d84acdbf106d2a542",
      "selected_result_fields": [
        8,
        9,
        11,
        12
      ],
      "selected_conclusions": [
        "nextColumns a A 3 = 9",
        "a 3 = 9",
        "carry a 4 = 1",
        "carry a (A-4) = 0"
      ]
    },
    {
      "step": 3,
      "case": "Growing incoming-clock arm",
      "selected_case_fields": [
        3,
        2,
        4,
        5
      ],
      "selected_conclusions": [
        "nextColumns a A 3 = 9",
        "a 3 = 9",
        "carry a 4 = 1",
        "carry a (A-4) = 0"
      ]
    },
    {
      "step": 4,
      "constructor": "⟨hEntry, hOutput, hA3, hLow, hHigh⟩",
      "result": "Both branches return the identical five-conjunct target."
    }
  ],
  "constructor_field_bindings": [
    {
      "output_index": 1,
      "statement": "ThirteenFiveNinePredecessorEntry a A",
      "all_branches": "hEntry from incoming-clock result.1",
      "growing_source": "incoming-clock result.1",
      "nongrowing_source": "incoming-clock result.1"
    },
    {
      "output_index": 2,
      "statement": "nextColumns a A 3 = 9",
      "growing_source": {
        "case_field": 3,
        "name": "hOutput"
      },
      "nongrowing_source": {
        "ancestry_field": 8,
        "name": "hOutput"
      }
    },
    {
      "output_index": 3,
      "statement": "a 3 = 9",
      "growing_source": {
        "case_field": 2,
        "name": "hA3"
      },
      "nongrowing_source": {
        "ancestry_field": 9,
        "name": "hA3"
      }
    },
    {
      "output_index": 4,
      "statement": "carry a 4 = 1",
      "growing_source": {
        "case_field": 4,
        "name": "hLow"
      },
      "nongrowing_source": {
        "ancestry_field": 11,
        "name": "hLow"
      }
    },
    {
      "output_index": 5,
      "statement": "carry a (A-4) = 0",
      "growing_source": {
        "case_field": 5,
        "name": "hHigh"
      },
      "nongrowing_source": {
        "ancestry_field": 12,
        "name": "hHigh"
      }
    }
  ],
  "mathematical_scope": [
    "The result is unconditional only with respect to the incoming q clock. It still requires the full supplied r→h→q→a history.",
    "The complete predecessor entry is retained as a predicate on the SAME a and A; no replacement numeral or independently chosen predecessor is introduced.",
    "The old nongrowing branch retains stronger conclusions about r,h,q. Those are not asserted across the growing branch. The selected common conclusion is exactly output9/source9 with actual fourth cuts1/0.",
    "No original196 occurrence, time bound, predecessor existence, global exclusion or native-fit statement is added.",
    "The proof contains only one incoming-clock call, one conditional nongrowth-ancestry call, disjunction elimination 和 exact conjunction constructors. It adds no arithmetic argument, finite enumeration or inverse search."
  ],
  "dependency_status": {
    "direct": [
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
        "source": "8f919610d625deb9800770b69d9870c3282e8642",
        "review": "7528d5d07f164e54e0eb09f3e83c64de144cf2ea",
        "native": "pending"
      },
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
        "source": "fd2e63b2c6d03794907a079d84acdbf106d2a542",
        "index": "b5e232ae6aa5ac6246a35d9d61b2823df36fbcf3",
        "independent_review": "Zero owns the separate review; no review result is presumed here.",
        "native": "pending"
      }
    ],
    "accepted_transitive": [
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        "source": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d"
      },
      {
        "module": "P196.Foundations.LychrelDigitSums",
        "source": "8a865176625283648a8a20dd2411ed77670eb0a2"
      }
    ],
    "external_recursive_closure_count": 4
  },
  "operations": {
    "native": 0,
    "official_replay": 0,
    "proof_reexecution": 0,
    "enumeration": 0,
    "parent_source_mutations": 0,
    "controller_changes": 0,
    "ref_changes": 0,
    "artifact_payload_acquisitions": 0,
    "original_log_acquisitions": 0
  },
  "publication": "Immutable source/API/audit/notes only. A later independently reviewed native gate must establish acceptance."
}
