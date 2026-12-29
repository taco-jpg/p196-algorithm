{
  "schema": "p196-g8-sixth-frontier-research.v1",
  "status": "SOURCE_ONLY_UNCOMPILED_AUTHOR_CHECKED_PEER_PENDING",
  "mathematical_scope": "Original23 G3=10,G4=8,G5=8 sixth column on the same actual U/V/R/G and terminal G/E/B/D rows.",
  "statement": {
    "terminal": "G6 is not13,14,18. The entire old TenEightTerminalResult and G6≠9 remain. Original ordinary sixth carries are(G,E,B)=(0,1,1), with exact original reflected carry and G→E→B→D equations.",
    "upper": "U6≤1 and the old SAME-ancestor implication U6=0→backU7=1 yield five exact correlated rows. All next ordinary carries U7,V7,R7 equal0.",
    "rows": [
      {
        "u": 0,
        "v": 1,
        "r": 3,
        "g": "7+z",
        "x": 1,
        "y": 0,
        "z": "actual reflected R7 bit"
      },
      {
        "u": 0,
        "v": 1,
        "r": 4,
        "g": 10,
        "x": 1,
        "y": 1,
        "z": 1
      },
      {
        "u": 1,
        "v": 2,
        "r": 5,
        "g": "11+z",
        "x": 0,
        "y": 0,
        "z": "actual reflected R7 bit"
      },
      {
        "u": 1,
        "v": 3,
        "r": 7,
        "g": "15+z",
        "x": 1,
        "y": 0,
        "z": "actual reflected R7 bit"
      },
      {
        "u": 1,
        "v": 3,
        "r": 8,
        "g": 17,
        "x": 1,
        "y": 1,
        "z": 0
      }
    ],
    "port_definition": "x=carry U(L−7),y=carry V(L−7),z=carry R(L−7), all original admissibility-bounded bits.",
    "significance": "The remaining G8/G5=8 branch has explicit same-history sixth ports for later column7 reasoning. This is not a P196 resolution or a standalone actual196 occurrence assertion."
  },
  "proof_outline": [
    "Original G5=8 and retained terminal state give E5=16 and B5=12+backE6. Existing private row and quotient helpers are referenced by exact module-qualified Lean private names rather than duplicated.",
    "Original carry transitions give ordinary G6/E6/B6=0/1/1. Original growing delay gives E6=G6%10+8+backG6, with backG6=(G6+backG7)/10.",
    "G6=13,14,18 gives E6=12,13,17. The new e=12/13 shifted two-flat bound gives D6≥11; e=17 reuses the existing public high-value theorem. Original all-low D6≤9 excludes these three values.",
    "The original flat U→V→R→G balances with ordinary011 and U6≤1 reduce to V6=2U6+x,R6=2V6+1+y,G6=2R6+1+z. The existing SAME-ancestor zero implication removes U6=x=0. Explicit small case proofs select five rows after retaining G6≠9,13,14,18.",
    "The actual endpoint retains its entire original23 parent and the complete same canonical ancestor tuple. It obtains D6≤9 from the already retained original hpal-derived all-low result, and transports both raw outputs through the original G→D and U→G maps at6."
  ],
  "prior_work_reused": [
    {
      "module": "Earlier000TenEightEightScalar",
      "source": "98b15325667a381c0e66c7403de9593e9f6a8e7f",
      "endpoint": "two_flat_one_high_values",
      "role": "e=17 terminal bound; no repeated proof"
    },
    {
      "module": "Earlier000TenEightEightPhysical",
      "source": "30bb22859f1807c267aa23f309e3d081035c5598",
      "endpoints": [
        "physical_ten_eight_eight_not_nine",
        "private eight_terminal_values",
        "private twelve_bit_division"
      ],
      "role": "complete old terminal obstruction and exact private arithmetic"
    },
    {
      "module": "Earlier000Terminal100TenEightEightSixthAncestors",
      "source": "a758e6e400ee91ae6c2274655dad27925a39047f",
      "audit": "549c4a030edfb3ab30719794b0e9c9c09956cb11",
      "packet": "73d2b80fada2b91149188bf66b44784174e33bbf",
      "role": "complete original23 parent, SAME canonical witnesses and U6=0 carry consequence"
    }
  ],
  "retention": {
    "original_inputs": 23,
    "whole_named_parent": 12437,
    "whole_expanded_parent": 56745,
    "whole_same_named_witness": 2941,
    "whole_same_expanded_witness": 13023,
    "no_added_actual_premise": true
  },
  "author_checks": {
    "git_blob": "7f39a19a79ef1ef491c0c533faa30e65406388b7",
    "computed_git_blob": "7f39a19a79ef1ef491c0c533faa30e65406388b7",
    "sha256": "88902a63905effeb42a3fe2e803096fe7f68100acbf60811a137ba49d17739c5",
    "bytes": 3310,
    "readback": "EXACT",
    "storage": "authorized_existing_GitHub_blob_API"
  },
  "history": {
    "checkpoint": {
      "git_blob": "6038e36e759425f0e741196390203de573ba8df8",
      "computed_git_blob": "6038e36e759425f0e741196390203de573ba8df8",
      "sha256": "9e31053468be2f52a34b6bf090737bae32fb0ef426e56f67753933ff290727f2",
      "bytes": 4006,
      "readback": "EXACT",
      "storage": "authorized_existing_GitHub_blob_API"
    },
    "original_physical_audit": {
      "git_blob": "b8d8c221c42a135a93d195632948d1f0d5eaf05a",
      "computed_git_blob": "b8d8c221c42a135a93d195632948d1f0d5eaf05a",
      "sha256": "2bcebf1dc2dd72e35e34ad9e8c0de7ad4dbfb7bc49e3f9bdcde46943717c31b7",
      "bytes": 10835,
      "readback": "EXACT",
      "storage": "authorized_existing_GitHub_blob_API"
    },
    "selected_physical_audit": {
      "git_blob": "dd4fb86368a194374199f721a371f31441dbefbe",
      "computed_git_blob": "dd4fb86368a194374199f721a371f31441dbefbe",
      "sha256": "3a75c8da74149e3d2f497498b2026b412fed87021a849ea1a05cf5b5e4f5c9a0",
      "bytes": 10775,
      "readback": "EXACT",
      "storage": "authorized_existing_GitHub_blob_API"
    },
    "construction_cleanup": {
      "git_blob": "13cd6ffeaea3e23220533c88ea627b9cc2cbc21c",
      "computed_git_blob": "13cd6ffeaea3e23220533c88ea627b9cc2cbc21c",
      "sha256": "5a97e9ac7256175a8804dada002028a2320224acc803323d7cdeea5715a5f861",
      "bytes": 1220,
      "readback": "EXACT",
      "storage": "authorized_existing_GitHub_blob_API"
    },
    "description": "During audit construction an unnecessary unverified namespace open was removed. All source, expected types and proof bodies were unchanged. No native failure or native acceptance is claimed."
  },
  "remaining": [
    "Independent source/API peer of the exact six selected bodies.",
    "Root-owned native admission after the exact existing dependency closure."
  ],
  "native_calls": 0,
  "parser_calls": 0,
  "enumeration_calls": 0,
  "provider_reproofs": 0,
  "ref_mutations": 0,
  "p196": "OPEN"
}
