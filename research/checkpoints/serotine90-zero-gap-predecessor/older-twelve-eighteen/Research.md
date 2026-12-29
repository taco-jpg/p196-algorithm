{
  "schema": "p196.older-EF.author.v1",
  "status": "SOURCE_ONLY_UNCOMPILED",
  "raw": {
    "module": "P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw",
    "endpoint": "twelve_eighteen_six_fourth_inverse",
    "source": {
      "bytes": 5134,
      "computed_git_blob": "74e95153a0c2c97f1d9fa957ee2dcf9b55a120b2",
      "sha256": "3d3161255a0864696f2a4d0c03c11fa5603d2441066a0f026f67c37b69470624",
      "git_blob": "74e95153a0c2c97f1d9fa957ee2dcf9b55a120b2"
    },
    "audit": {
      "bytes": 1048,
      "computed_git_blob": "a96f186910f57635813e4e1ddc948d305ce2ec59",
      "sha256": "daefb63452f9ac3897066030bee0c48cb2d0c812da752db2895984207bd47e10",
      "git_blob": "a96f186910f57635813e4e1ddc948d305ce2ec59"
    },
    "explicit_inputs": 12
  },
  "actual": {
    "module": "P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual",
    "endpoint": "actual196_twelve_eighteen_six_two_predecessors",
    "source": {
      "bytes": 6310,
      "computed_git_blob": "46b000650770f73baa5ebc586811d84d3540c10d",
      "sha256": "b048205ce23ef99ca470e75e64bb603392d4ba5201c941bc2c8ee251d69294d0",
      "git_blob": "46b000650770f73baa5ebc586811d84d3540c10d"
    },
    "audit": {
      "bytes": 2011,
      "computed_git_blob": "1c2fca02c03b9bac3d0a9945a586a3723fa6bf5a",
      "sha256": "3af045535e828d751ce42370b099f9cfca2e4ab16f51cb8d3972fce00a507ff8",
      "git_blob": "1c2fca02c03b9bac3d0a9945a586a3723fa6bf5a"
    },
    "explicit_inputs": 13
  },
  "first_inputs": {
    "bytes": 517398,
    "computed_git_blob": "79208c9cfba233d130a7702f29bc80d5b08a0f4a",
    "sha256": "f45a2e636cc75a55b1f389f181f8e13ca2239d68c7786e994b188a5eeeedeef3",
    "git_blob": "79208c9cfba233d130a7702f29bc80d5b08a0f4a",
    "readback": "EXACT"
  },
  "first_intent": {
    "bytes": 1029,
    "computed_git_blob": "5c808142deccdb21cb2c0753d00d02366596be77",
    "sha256": "95fb2ae1036b45d966322513d4859907c2e31960d9e3246d2986cf3c37118395",
    "git_blob": "5c808142deccdb21cb2c0753d00d02366596be77",
    "readback": "EXACT"
  },
  "first_observer": {
    "bytes": 3488,
    "computed_git_blob": "2081a5f5bb92c315df8ebb60663e8b5cfa478119",
    "sha256": "44a4ca9c7a4193e44616f357f22ac047a933e8858462841569339fafe16fb1da",
    "git_blob": "2081a5f5bb92c315df8ebb60663e8b5cfa478119",
    "readback": "EXACT"
  },
  "first_result": {
    "bytes": 1783,
    "computed_git_blob": "a010db778275b0ded8ad7152f4f3d366b821168f",
    "sha256": "71e9d2e080f4aa1013f57ef31a1107ac56c393b6f75e071341c1fb6bd517949e",
    "git_blob": "a010db778275b0ded8ad7152f4f3d366b821168f",
    "readback": "EXACT"
  },
  "mathematical_statements": [
    "Any admissible q of widthL>=4 whose nextColumns prefix is [12,18,6+9epsilon,3+9theta], epsilon/theta<=1, is nongrowing and has exact prefix [6,9,3+4epsilon,1+5theta+10epsilon]. Low carries1..4 are [0,0,0,epsilon]; reflected carries L-1..L-4 are [0,0,epsilon,1-theta]. The outgoing carry0 and complete nextWidth=L are also retained.",
    "For a SAME canonical actual196 E row d at time t, widthL>=5 and that four-column prefix, 2<=t and7<=L. Its SAME canonical F row f at t-1 has widthK=L, admissibility, the complete flat inverse result and whole nextColumns map. The SAME F predecessor p at t-2 is growing, has widthJ with J+1=K and6<=J, full admissibility/nextWidth/nextColumns, and the whole iterPairs2 map back to supplied E. No age premise is added."
  ],
  "manual_review": [
    "Accepted Prefix even_no_overflow_inverse handles output12 at i0 and output18 at i1 with actual zero low/back ports. It avoids reconstructing the historical private eighteen-source lemma.",
    "Accepted generic nongrowing_inverse_unique handles i2 output6/15 under low0/back0, then i3 output3/12 under low0/backepsilon. Exact quotient/parity helpers carry the correlated epsilon/theta values. Every reflected index is L-1-i, normalized to L-3/L-4.",
    "Width5 reflects E1 to E3, contradicting18 versus3/12. Width6 reflects E2 to E3, contradicting6/15 versus3/12. Both small cases are explicitly discharged before the actual incoming theorem is used.",
    "The public full10 actual F theorem supplies growing p from the SAME canonical f and F0/F1/F2. It directly consumes accepted M203 rather than rebuilding it. The E/F source copies hRaw before destructuring so the entire14-clause result is returned unchanged.",
    "The clock t>=2 is derived from the actual F width. orbit_add and accepted iterPairs_representation/canonical_columns_agree prove the whole two-step map on supplied d, with canonical p at exactly t-2. Both public proofs have zero omega calls and no sorry, admit, unsafe or added axiom."
  ],
  "suppliers": {
    "prefix": {
      "bytes": 11637,
      "computed_git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6",
      "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
      "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
    },
    "foundation": {
      "bytes": 218799,
      "computed_git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    "generic": {
      "bytes": 7614,
      "computed_git_blob": "712f5034370d4aa45ecdaa613e20390ced9992e4",
      "sha256": "6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9",
      "git_blob": "712f5034370d4aa45ecdaa613e20390ced9992e4"
    },
    "slice01": {
      "bytes": 21587,
      "computed_git_blob": "32676df3481076f8e3f11f38a98de0791e71511c",
      "sha256": "4117970c7ab686cc0785e7e9ca46dbf5132c4192fdf6e01c8c6557648007ec0b",
      "git_blob": "32676df3481076f8e3f11f38a98de0791e71511c"
    },
    "previous": {
      "bytes": 6941,
      "computed_git_blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
      "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
      "git_blob": "0627fd8413ed702cf77112898a4be969d1be6e7b"
    },
    "F_actual": {
      "source": {
        "bytes": 4551,
        "computed_git_blob": "eb2dbf5bac59dec2f4bf1226d92388c0f506d92a",
        "sha256": "1993e4597c19a4360c260d5e8fb3fdb742e00e87c97014b77aad0ca0b41f161d",
        "git_blob": "eb2dbf5bac59dec2f4bf1226d92388c0f506d92a"
      },
      "audit": {
        "bytes": 973,
        "computed_git_blob": "1b6b04697028174f2d9c9b495c7137e2017c2db7",
        "sha256": "27a950bcb6fd7045bb70e2647a5c990d8c0dbfeff0948f678313211941770675",
        "git_blob": "1b6b04697028174f2d9c9b495c7137e2017c2db7"
      },
      "peer": "0074f31e78ef0b6cfd271b5e2e0d88b8b5d5b9a2",
      "status": "SOURCE_ONLY_INDEPENDENTLY_REVIEWED"
    },
    "M203": {
      "source": "2f118738e1a27ec3454ba6c5045d2fac310e36fd",
      "acceptance": "f6ec19ae281fb52bc68ef368e700d94c2a4fd112",
      "object": "b5b2837071c2ebdc31acacd04809589111827f06",
      "status": "HISTORICALLY_ACCEPTED; exact object admission required before native consumer run"
    }
  },
  "remaining_work": [
    "Independent source review and native compile/replay/full-type audit for both new modules and the new F supplier chain.",
    "Join this history to the already supplied S12 older E witness without replacing its existing rows or ports.",
    "Use the SAME growing predecessor of F to constrain epsilon/theta and older carries. The proposed exclusion epsilon=theta=1 remains unformalized at this checkpoint."
  ],
  "significance": "Adds the next two actual ancestors in the unresolved incoming14/S12 history. No whole terminal branch or P196 resolution is claimed.",
  "native_invocations": 0,
  "parser_invocations": 0,
  "enumerations": 0,
  "accepted_provider_reproofs": 0,
  "provider_edits": 0
}
