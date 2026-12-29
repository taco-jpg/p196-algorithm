{
  "schema": "p196.s12-fifteen-sixth.research-checkpoint.v1",
  "status": "COMPLETE_LEAN_SOURCE_AND_FULL_AUDITS_UNCOMPILED_PEER_PENDING",
  "scope": "Narrow conditional SAME-history B4=15 sixth-column consequence. Root assigned this lane; native_route owns the generic E/F/G inverse and incoming_review owns the distinct F fifth inverse.",
  "modules": [
    {
      "module": "P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical",
      "source": {
        "bytes": 3117,
        "computed_git_blob": "2184f1b9620b0fc00b4c5c8cdc5354a8194ecab2",
        "sha256": "5c1d5add812350bbde1c9236fcb255ad2b587dcde38d38d3bd327a6a54bd48e3",
        "git_blob": "2184f1b9620b0fc00b4c5c8cdc5354a8194ecab2",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 952,
        "computed_git_blob": "5c8a38818c681e536119ad66647ce155e25d0814",
        "sha256": "76d9fd7c782c7f6bb31f313a476cc0f6bebd8337810356a933299c519c028dce",
        "git_blob": "5c8a38818c681e536119ad66647ce155e25d0814",
        "readback": "EXACT"
      },
      "endpoint": "nongrowing_sixth_zero_reverse_bound",
      "full_inputs": 12,
      "result": "C5<=4, R5<=9, R5=2*C5+backC6, R5+backR6<=9, 2*C5+backC6+backR6<=9, lowC6=lowR6=0."
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth",
      "source": {
        "bytes": 27182,
        "computed_git_blob": "af0c937469f19bd51ad7bd247346d41234866f1d",
        "sha256": "aa483e76f7a7c0e59ec1e9ad58d93c1443292901804dc16d7edba916ee8a995b",
        "git_blob": "af0c937469f19bd51ad7bd247346d41234866f1d",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 34429,
        "computed_git_blob": "d3224c464cbe5dd6abbd04a111d1175d4ae7209a",
        "sha256": "d30880c2594bdada59db6cbf9225472947a79b0a89147d3822b08c18dbd66f03",
        "git_blob": "d3224c464cbe5dd6abbd04a111d1175d4ae7209a",
        "readback": "EXACT"
      },
      "endpoint": "actual196_s12_fifteen_sixth",
      "full_inputs": 12,
      "result": "The whole zero-theta actual result is retained literally; the SAME r,R,c,C,e,K history gains the complete seven-part tail only under B4=15."
    }
  ],
  "mathematical_certificate": [
    "The retained zero-theta matched ports give lowR5=lowC5=backC5=0. B4=15 selects backR5=0 from the original correlated B15/B16 disjunction.",
    "The accepted reflected carry transition at column5 gives (C5+backC6)/10=0 and (R5+backR6)/10=0, hence both sums are at most9.",
    "The retained nongrowing C->R map and accepted folded emission give R5=C5%10+(C5+backC6)%10. The zero quotient makes both arguments less than10, so R5=2*C5+backC6.",
    "Consequently 2*C5+backC6+backR6<=9, giving C5<=4 and R5<=9. The ordinary recurrences with lowC5=lowR5=0 then give lowC6=lowR6=0.",
    "The actual consumer copies its complete parent and matched history before destructuring, applies the new raw bound to the SAME canonical r and c, and retains every original row/map/carry conclusion. Its header remains the parent's exact twelve inputs; no new age, sixth-digit or branch premise is added."
  ],
  "exact_physical_contract": {
    "header": "(r c : Nat → Nat) (L : Nat)\n    (haR : Admissible L r) (haC : Admissible L c) (hL : 6 ≤ L)\n    (hFlatC : carry c L = 0)\n    (hMap : ∀ i, i < L → nextColumns c L i = r i)\n    (hLowR5 : carry r 5 = 0) (hLowC5 : carry c 5 = 0)\n    (hBackR5 : carry r (L - 5) = 0)\n    (hBackC5 : carry c (L - 5) = 0)",
    "result": "FifteenSixthTailPorts r c L"
  },
  "actual_header": "(t H a : Nat) (d : Nat → Nat)\n    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)\n    (hd : Canonical (orbit 196 t) d H)\n    (h0 : columnSum d H 0 = 14)\n    (h1 : columnSum d H 1 = 2 + 9 * a)\n    (h2 : columnSum d H 2 = 2)\n    (h3 : columnSum d H 3 = 9)",
  "actual_added_conclusion": "(columnSum d H 4 = 15 →\n        FifteenSixthTailPorts (columnSum r R) (columnSum c C) R)",
  "dependency_status": {
    "foundation": {
      "module": "P196.Foundations.LychrelDigitSums",
      "source": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "object": "63f80c5d3211e3835241337b7622593246519fb3",
      "status": "ACCEPTED_PROVIDER_REUSED_WITHOUT_REPLAY"
    },
    "zero_theta_parent": {
      "source": {
        "bytes": 26777,
        "computed_git_blob": "9315b822c3ec53af179a5742d78fd61ae0287787",
        "sha256": "74699ebb5c5c33982222370ed3fcf26bcaf8ca15d12d185398c62f4b6868586d",
        "git_blob": "9315b822c3ec53af179a5742d78fd61ae0287787",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 28725,
        "computed_git_blob": "1674822e3406e94c1d47ae82defd3a88117fe503",
        "sha256": "a923a532552c47b6342d605cb7fbc931d1863ddfb9602fa6b2502b9f13fb2205",
        "git_blob": "1674822e3406e94c1d47ae82defd3a88117fe503",
        "readback": "EXACT"
      },
      "peer": {
        "bytes": 14350,
        "computed_git_blob": "58b45f5bdb78b51ac39f44da4b2e6ca64a5a833a",
        "sha256": "5019ec4d2e9d143694cb59796b3e2ddf933d25d8b6790a1131a5299d06b9069e",
        "git_blob": "58b45f5bdb78b51ac39f44da4b2e6ca64a5a833a",
        "readback": "EXACT"
      },
      "status": "SOURCE_REVIEWED_NATIVE_PENDING"
    }
  },
  "author_first": {
    "bytes": 8886,
    "computed_git_blob": "4da453424e7853408d13877727b86a74410fb00b",
    "sha256": "e449569b4ec7ef93ab18fc107a1ec34139fd43924d0983a62dc3d49b6470f212",
    "git_blob": "4da453424e7853408d13877727b86a74410fb00b",
    "readback": "EXACT"
  },
  "refinement_history": {
    "record": {
      "bytes": 2034,
      "computed_git_blob": "fcf21b8dd9346f1c83f8fc7285b5d2c5d5c7a4c6",
      "sha256": "78ce60672549eb7502e4e7345b40efee40c5e8be9af204f2b8ce1a06360846bb",
      "git_blob": "fcf21b8dd9346f1c83f8fc7285b5d2c5d5c7a4c6",
      "readback": "EXACT"
    },
    "original_actual_source": {
      "bytes": 27120,
      "computed_git_blob": "e398b918b86045afd04971f751d3f9b719890f25",
      "sha256": "6c69c4483f2ee520afa0697c3889d62f2c10c7f4f7cf079011484c1540a918a8",
      "git_blob": "e398b918b86045afd04971f751d3f9b719890f25",
      "readback": "EXACT"
    },
    "description": "Before any native execution, official Lean4.19 substEq inspection showed that subst hRH on R=H would eliminate H. The selected source instead forms H=R and H=C and substitutes those named equalities, retaining the explicit H used by the final call. Complete statements and audit are unchanged. Original source is preserved."
  },
  "source_api_evidence": {
    "nat_mod_url": "https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Data/Nat/Div/Basic.lean",
    "nat_mod_identity": {
      "bytes": 21294,
      "computed_git_blob": "5b76ca844b9d02717cf6d522aa899e9238de81cf",
      "sha256": "944894bc7e2f1584dee70f47eb12250623af2f1a9e315f36575e696cc8b3985f"
    },
    "subst_identity": {
      "bytes": 10859,
      "computed_git_blob": "b061399cce94d3ea20dd32ae3cfa6e7aa2ffcd2b",
      "sha256": "68721acaa62061f8a219e3fcdbfae55d4de9fff7596958591216350f581ce14d",
      "url": "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Tactic/Subst.lean",
      "publication_status": "UPSTREAM_CONTENT_IDENTITY_ONLY"
    },
    "qualification": "These identify exact fetched official source text, not new published repository blobs."
  },
  "remaining_obligations": [
    "Independent source/API review of both selected modules and full audits.",
    "Native compile, same-object official checker, complete imported audit for pending providers and then these two modules in dependency order."
  ],
  "native_invocations": 0,
  "parser_invocations": 0,
  "enumerations": 0,
  "source_sorry_or_admit": 0,
  "custom_axioms": 0,
  "accepted_provider_reproofs": 0,
  "branch_ref_mutations": 0,
  "p196": "This packet narrows the actual B15 branch. It does not resolve the B16 branch or the P196 conjecture."
}
