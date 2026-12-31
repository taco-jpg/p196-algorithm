{
  "schema": "P196_CACHED_SHORT_PHYSICAL_BLOCK_FINDING_V1",
  "status": "PRELIMINARY_ANALYTIC_ARGUMENT_LEAN_STATEMENT_SAVED_NOT_PROVED",
  "cache_delta": "12e1a473ac09037750d619272558c6a65f24cbb2",
  "prior_cache": "63671aacfc64f812f5ac32c10ed966f7cc5d53f9",
  "root": [
    1,
    7,
    7,
    8,
    14,
    14,
    9
  ],
  "initial_same_history": "Exact current/P/R seven-word rows in saved survey input.",
  "scope": "Existing cached edges only through root backward depth8. No inverse evaluation or broader frontier expansion.",
  "failed_edge_visits": 458,
  "short_suffix_counts": {
    "3": 74,
    "4": 91,
    "5": 69,
    "6": 64,
    "7": 124,
    "8": 3,
    "9": 1,
    "10": 32
  },
  "three_edge_families": {
    "lower_port_family": 48,
    "upper_port_family": 26
  },
  "new_high_example": {
    "backward": [
      [
        4,
        18,
        5,
        12,
        5,
        12,
        7
      ],
      [
        2,
        9,
        2,
        16,
        2,
        6,
        3
      ],
      [
        1,
        4,
        11,
        7,
        11,
        2,
        11
      ],
      [
        10,
        3,
        17,
        9,
        1,
        1,
        9
      ]
    ],
    "second_variant": [
      10,
      12,
      17,
      9,
      1,
      1,
      9
    ],
    "forward_modes": [
      "G",
      "NG",
      "NG"
    ],
    "argument": [
      "A6=3,lowA6=0,image6=7 force reflectedA7=1,henceA7>=9.",
      "B6=11,lowB6=0,image6=3 force reflectedB7=1;lowB7=1 andNG image7=A7>=9 then forceB7>=14.",
      "C5=1,C6=9,lowC6=0,G image6=11 force reflectedC6=1 andreflectedC7=1.",
      "The G delayed digit at7 is(9+1)%10=0,soB7=(C7+lowC7)%10<=9,contradiction."
    ],
    "physical_room": "Each displayed row has unequal first/seventh values,so original symmetry plus7<=width gives8<=width."
  },
  "reusable_templates": [
    "Low-side family: reflectedA7=0 givesA7<=9;B incoming cuts7=(0,0) then giveB7<=4;G delayed digit>=5 contradicts this.",
    "High-side family: reflectedA7=1 givesA7>=9;B incoming cuts7=(1,1) then giveB7>=14;G delayed digit<=4 boundsB7<=13,contradiction."
  ],
  "qualification": "The74 shortest blocks are computational witnesses in this bounded survey. They are not a branch-coverage theorem or proof that every physical root history fails. Generic templates and the new high example still need Lean proofs.",
  "lean_statement": {
    "bytes": 1047,
    "sha256": "2983a0bf87759f8391f5fa552e325c4c83e6752e0f83263e69152c15602905a1",
    "git_blob": "604d3fd27f91016153e2c51e4465a090a8ff0efa"
  },
  "shelved_filter88": {
    "source": {
      "bytes": 2094,
      "sha256": "2218ac09cdb8b4eb03a293dea8df1a2ea146e69f3a1bab76b8fc8e7bcebfab99",
      "git_blob": "0a8c955b0393f21b9e847cb82c7fdd8a47b94408"
    },
    "status": "SHELVED_UNSELECTED_SOURCE_ONLY_NO_AUDIT_OR_NATIVE",
    "owner_of_selected_stronger_bridge": "Root972",
    "selected_bridge_source": "eaea3b5e15cf9a597571703cffb6de5b9d6b5580"
  },
  "inverse_evaluations": 0,
  "native_calls": 0
}
