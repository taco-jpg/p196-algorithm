{
  "schema": "p196-S12-older-zero-fifth-author-research-v1",
  "status": "COMPLETE_LEAN_SOURCE_AND_FULL_AUDIT; AUTHOR_COMPARISON_PASS; PEER_AND_NATIVE_PENDING",
  "module": "P196.Direct196Nongrowth.Earlier000S12OlderZeroFifthHistory",
  "endpoint": "actual196_s12_older_zero_fifth_history",
  "source": {
    "bytes": 30381,
    "computed_git_blob": "54ad7c6a6ec6fc3cb169648e3b3b8869ff50c8bf",
    "sha256": "e13db83cdf69723b37e18c97b531c34fd6bc0b40b8632502382a35acd57b5487"
  },
  "audit": {
    "bytes": 35709,
    "computed_git_blob": "882debb2dc71bff3e6fe11c14e04dbb01c64d26b",
    "sha256": "ee2d8521b5127b162a0e2c5178662f52b532629ac257eeef2d7f2320ad4e70b7"
  },
  "public_inputs": "Exactly the original twelve inputs t,H,a,d,ht,hH,haBit,hd,h0,h1,h2,h3. No branch, age, or width premise was added.",
  "retained_contracts": {
    "entire_S12_parent": {
      "source": {
        "bytes": 26777,
        "computed_git_blob": "9315b822c3ec53af179a5742d78fd61ae0287787",
        "sha256": "74699ebb5c5c33982222370ed3fcf26bcaf8ca15d12d185398c62f4b6868586d"
      },
      "audit": {
        "bytes": 28725,
        "computed_git_blob": "1674822e3406e94c1d47ae82defd3a88117fe503",
        "sha256": "a923a532552c47b6342d605cb7fbc931d1863ddfb9602fa6b2502b9f13fb2205"
      },
      "source_conclusion_characters": 19901,
      "expanded_conclusion_characters": 26026
    },
    "same_six_witness": {
      "source_characters": 2610,
      "expanded_characters": 4853,
      "scope": "The r/R/c/C/e/K selected from hOld.2.2 is repeated unchanged, before the appended older witness."
    },
    "full_F_history": "All sixteen inherited canonical/admissible/width/one-step/two-step clauses are transported from the selected full13 F theorem."
  },
  "mathematical_result": {
    "timeline": [
      "d at t",
      "r at t-1",
      "c at t-2",
      "e at t-3",
      "f at t-4",
      "p at t-5"
    ],
    "unconditional": [
      "2 ≤ t - 3",
      "7 ≤ K",
      "M = K",
      "J + 1 = M",
      "The complete f→e, p→f, p→e maps are retained."
    ],
    "existing_trigger": "columnSum d H 4 = 14 ∨ columnSum d H 4 = 15 ∨ columnSum d H 4 = 16",
    "epsilon": "carry (columnSum e K) (K - 2)",
    "theta": "carry (columnSum e K) (K - 3)",
    "conditional_ports": [
      "columnSum f M 4 + epsilon = 10",
      "carry (columnSum f M) 5 = 1",
      "carry (columnSum f M) (M - 5) = epsilon"
    ],
    "correlated_prefixes": [
      {
        "epsilon": 0,
        "F_prefix": [
          6,
          9,
          3,
          1,
          10
        ],
        "ordinary_carry_at_5": 1,
        "reflected_carry_at_5": 0
      },
      {
        "epsilon": 1,
        "F_prefix": [
          6,
          9,
          7,
          11,
          9
        ],
        "ordinary_carry_at_5": 1,
        "reflected_carry_at_5": 1
      }
    ],
    "qualification": "Necessary conditions on the SAME actual orbit history. Both epsilon branches remain. This does not prove or disprove P196."
  },
  "proof_api_review": {
    "extraction": "hOld.2.2 gives the original six witnesses. hTupleKeep is saved before destructuring.",
    "E_profile": "hEPorts.2.2.1 gives E0=12. The retained thirteen-part forced profile gives E1=18, E2=6+9 epsilon, E3=3+9 theta.",
    "bit_bounds": "canonical_admissible and carry_bounded apply at K-2 and K-3, both ≤K.",
    "provider_application": "actual196_twelve_eighteen_zero_fifth_predecessors is called at (t-3),K,epsilon,theta,e on those exact values.",
    "age_width": "hFE.1.1 gives 2≤t-3; hFE.1.2.1 gives 7≤K.",
    "older_witness": "hFE.2 provides f,M,p,J and the complete history before the fifth conditional.",
    "normalization": "Only Nat.sub_sub and Nat.reduceAdd rewrite (t-3)-1 and (t-3)-2.",
    "final_trigger": "The unchanged ZeroThetaS12FifthPorts applied to the existing B4 trigger supplies theta=0 and E4=0; hFZero is then applied to those exact proofs."
  },
  "previous_work_reused": {
    "fifth_pair_packet": "a5f4712ac1847ec49e93cbfefd4e3f6a0590813e",
    "original_pair_author_first": "ea4374db61e355d5518e84aaaee281f6d54ba839",
    "original_pair_author_checks": "16/16; not rerun",
    "original_join_checkpoint": "c46e5608e15708903192db622dac358bb25c0f1e",
    "selected_sources_and_audits_changed_since_checkpoint": false
  },
  "author_first": {
    "bytes": 6180,
    "computed_git_blob": "fccbb1eab7068ee291cb17ab4b51a7d5abd99ca1",
    "sha256": "bacb53f69c31747eab6da54e6fe19b507e432c06fc1b72f06510973817b71f7a",
    "git_blob": "fccbb1eab7068ee291cb17ab4b51a7d5abd99ca1",
    "readback": "EXACT"
  },
  "unresolved_obligations": [
    "Independent full source/API review of the three-module packet.",
    "Native Lean compilation, official same-object replay, complete imported audits against the accepted recursive dependency closure."
  ],
  "execution": {
    "lean": 0,
    "lean_parser": 0,
    "official_replay": 0,
    "imported_audit": 0,
    "numeric_enumeration": 0,
    "source_edits": 0,
    "audit_edits": 0,
    "activation": 0
  }
}
