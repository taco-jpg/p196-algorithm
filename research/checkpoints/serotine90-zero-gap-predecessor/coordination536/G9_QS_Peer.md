{
  "schema": "p196.g9.qs-column6.independent_review.v1",
  "status": "PASS_SOURCE_API_ONLY_NO_STATIC_DEFECT_FOUND",
  "selection": {
    "packet": "75564b51d52fe0e8d810a2215d9b206dc8edc39a",
    "raw": {
      "bytes": 5689,
      "computed_git_blob": "2f1dfccc8fc537a389a52bc360eeee69c6a2a88d",
      "sha256": "6bb97f40dc9b10b65c4c8437174cb4060f5b588fdadf19b11fc608bfa4b48138",
      "git_blob": "2f1dfccc8fc537a389a52bc360eeee69c6a2a88d",
      "readback": "EXACT"
    },
    "raw_audit": {
      "bytes": 3025,
      "computed_git_blob": "29d4d69e8594092f97ccf1652bf41ac3967dae8b",
      "sha256": "435a1f75abb0af7d0baf473921074786e169ff70cbc06ea65308033ef6eadc73",
      "git_blob": "29d4d69e8594092f97ccf1652bf41ac3967dae8b",
      "readback": "EXACT"
    },
    "actual": {
      "bytes": 24025,
      "computed_git_blob": "50acf3f9f08995785b1a555995b2639f3c623cae",
      "sha256": "ec23870c4ac119326f62d9f78ded618cd041e7a99aa2bea48f3556f259d05383",
      "git_blob": "50acf3f9f08995785b1a555995b2639f3c623cae",
      "readback": "EXACT"
    },
    "actual_audit": {
      "bytes": 97535,
      "computed_git_blob": "af1f25b6daa8b42afcdac17f1ff88805b83b74d9",
      "sha256": "35f8ef42c0501d8bb89c1a9cc55b5247777500a05d773e6f8d3684bfb63980d0",
      "git_blob": "af1f25b6daa8b42afcdac17f1ff88805b83b74d9",
      "readback": "EXACT"
    }
  },
  "independence": "Reviewer authored none of the selected sources. The already completed parent peer a96b02d5/d9b744e4 is consumed directly. No author inspector was replayed, no supplier proof was independently rerun.",
  "mathematical_statement": "Under the original21 actual hypotheses, retain the entire preceding G9/U3=13/G4=4 result and the SAME final a/K/e/J/b/H witness. That branch forces six matched (U6,Q6,S6,backQ6,backS7) rows: (5,1,10,0,0),(5,10,14,1,1),(6,2,10,0,1),(6,11,15,1,0),(7,3,11,0,0),(7,12,15,1,1). The actual ordinary carry Q7 equals backQ6; ordinary S7=1.",
  "manual_review": [
    "The original S5=11 with a bounded ordinary carry forces lowS6=1. Original Q5=4 forces lowQ6=0. Both widths are at least7 in the physical API, so index6 is active; the actual witness supplies J,K>=9 and L>=10.",
    "The growing Q emission at6 uses the delayed value from Q5=4 and the SAME reflected carry Q(K-6). The original reverse transition supplies the inner carry Q(K-7). The existing growing_source_balance is called exactly at A=4,B=U6-4,p=0. U6 in5/6/7 supplies 1<=B<=8. All coefficient/bit strict hypotheses are explicitly converted with Nat.lt_succ_of_le.",
    "The resulting Q6=(U6-4)+9*backQ6 and ordinaryQ7=backQ6 use the accepted API directly. No growing inverse proof is copied or a new ancestor chosen.",
    "The flat S emission uses original lowS6=1 and backS6=1. For Q6=1/2/3, its permitted S6 values are10/10/11 with inner bits0/1/0; for Q6=10/11/12, S6=14/15/15 with inner bits1/0/1. The source keeps all six rows. The retained 10<=S6<=15 bound gives lowS7=1.",
    "The actual wrapper selects its original final six-witness tuple once from hOld.1.1.2. Its selected Q5/S5/backS6 ports come from hWitness.2; its canonical histories from hWitness.1.1.1.1.1.1; its original matched widths from hWitness.1.1.1.1.2. These full projection targets were independently extracted.",
    "The original S->Q map is evaluated at6 using the existing domain bound6<K; the Q->U map uses6<L. The respective admissible rows remain S at J and Q at K. The raw API does not silently require equality of those widths.",
    "Both raw imported examples and both expanded raw examples match the full12/full17 contracts. The actual named and fully expanded examples match the full21 contract, including the complete retained parent and SAME witness. No hpal, D3, D6 or other actual premise is added.",
    "No new namespace omission, partial public input type, independently chosen carry, unproved declaration, unavailable by_contra tactic or source/API association defect was found in this delta. Native compilation remains necessary and has not been inferred from the source review."
  ],
  "observations": {
    "first": {
      "git_blob": "2407e21f9ffe4864a4674063f904dfaedf095a75",
      "computed_git_blob": "2407e21f9ffe4864a4674063f904dfaedf095a75",
      "sha256": "c3cb3ed842e7608f49e836918cc85594e0612354cea897f9839aac1c7e7d79f4",
      "bytes": 24730,
      "readback": "EXACT",
      "storage": "authorized_existing_GitHub_blob_API"
    },
    "counts": {
      "passed": 38,
      "total": 38,
      "endpoints": 3,
      "examples": 6
    },
    "retained_lengths": {
      "parent_source": 14299,
      "parent_expanded": 59307,
      "same_witness": 2325,
      "same_witness_expanded": 9507
    },
    "first_comparison": true,
    "corrections": []
  },
  "inputs": {
    "git_blob": "0a9b631c5d7ad82b59d7033978d9006085d38276",
    "computed_git_blob": "0a9b631c5d7ad82b59d7033978d9006085d38276",
    "sha256": "6155ca6f642530ffe83801241f57721eb1009ed411c8dd949eb684fc5f48eb14",
    "bytes": 476872,
    "readback": "EXACT",
    "storage": "authorized_existing_GitHub_blob_API"
  },
  "inspector": {
    "git_blob": "f72410b9f2e6947c49224441d8893a5fab08348d",
    "computed_git_blob": "f72410b9f2e6947c49224441d8893a5fab08348d",
    "sha256": "d8b821380cfd9bf7e4138c6d0f4d1566890aaf22b086cd77ad52cd6bf8b74be6",
    "bytes": 8856,
    "readback": "EXACT",
    "storage": "authorized_existing_GitHub_blob_API"
  },
  "generic_supplier": {
    "source": "b074a509c085e951b92e16d328cd078e86df54cb",
    "reported_original_object": "752f32150cbeb521015ee432f8ced1e594b067e0",
    "scope": "Exact full public source API checked; no provider compilation/replay/admission performed."
  },
  "parent_peer": {
    "review": "a96b02d5e60668974c89843ac7c9b009a1b60ad7",
    "index": "d9b744e4155e6bceb0d96c3ac4e9e6e9b0ee1ab4"
  },
  "verification": {
    "native_compile": 0,
    "official_replay": 0,
    "full_audit_execution": 0,
    "lean_parser": 0,
    "finite_enumeration": 0,
    "branch_changes": 0
  },
  "changes_to_selected_artifacts": [],
  "significance": "This extends the surviving G9 same-word ancestry at the next column and exposes correlated ordinary/reverse carries for the next older B->S analysis. It does not exclude the branch or resolve P196."
}
