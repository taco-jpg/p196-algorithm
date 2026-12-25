## Accepted alternative proof for all three compatible RIGHT roots

**P196 remains UNRESOLVED.** Exact source `P196.NeutralNineCap.CompatibleRightFourDefects` passed the unchanged official gate 和 completed original-byte/independent semantic binding.

### Prior accepted scope

The root-0 four-non-nine bound was already accepted in SparseFour. The archived RIGHT-width-4 和 RIGHT-width-5 exclusions also already have complete accepted records. This publication records an **alternative all-three-root compatible argument**, with **no first-discovery claim**.

The exact [prior acceptance audit](https://github.com/taco-jpg/p196-algorithm/blob/ca6b7815c40d0ba70dcedf8bc9582846d258804a/research/checkpoints/13b-neutral-right-width45-prior-proof-recovery/AUDIT.json) has SHA256 `988db309c67ca44071edb01561b15c8a0ad9b30679328fbf58c6ce7f8f55d45e`. It binds old RIGHT4 proof `15fcc7c9`, old RIGHT5 proof `c9282946`, 和 SparseFour's original audits. The new combined RIGHT4/RIGHT5 package remains unlaunched, with prior accepted scope reused. Completed computation journals remain preserved with this novelty qualification.

### Exact mathematical statement

Under `LeftCaps228 P` 和
`ReturningNeutralRightCap (fun t => leftCarry (P t) t) R`, the SAME free RIGHT word satisfies:

```lean
∀ k : Fin 3,
  4 ≤ ((R (76*k.val)).filter (fun x => decide (x ≠ 9))).length
```

The second endpoint gives `4 ≤ (R t).length` for every `t < 228`. Actual LEFT-derived carries, complete collars 和 returning edges are retained. Extra width, nonemptiness, or fixed-carry premises are absent.

The proof combines the accepted SAME-word terminal triples with the automatic neutral charge law. Scalar charge arithmetic rules out an entirely neutral prefix before those triples. The earlier prefix contains another non-nine coefficient, 和 constant width transports the root width bound to every row. This argument constructs no cap witness.

### Exact original evidence

- Run [51749471650](https://github.com/taco-jpg/p196-algorithm/actions/runs/51749471650), job `159978787580`, head `88794b390c8c6f8dafb77aeeb2f3b3163f9bd293`; strict verification `116.60252021` seconds.
- All four official phases passed; tooling regressions passed. Exactly 183 selected source identities, 182 accepted parents, one object, one fresh replay 和 two selected endpoint inventories are bound.
- Source SHA256 `c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5`.
- Object SHA256 `f22efcbbf35af77a4156d9d63b69143506b4bacd2ca8f9ddd06702059ee2a748`, `341440` bytes.
- Fresh replay key `d560deade2c32a6ecfcbb1a5dd437a882e5fd1f3c372c52167db53e27e64d14e`.
- Both selected inventories are original-log-visible 和 contain exactly `propext, Classical.choice, Quot.sound`. Dependency prints are preserved without being counted as new endpoints.
- Later maintenance failed on missing `tools/audit_checkpoints.py`; that failure is separate from completed proof verification. Historical pre-execution labels remain verbatim.

[Final PROOF.json](https://github.com/taco-jpg/p196-algorithm/blob/42ae1b19bed1761a81cacf771b7a020556add996/research/checkpoints/13b-compatible-right-four-defects-recovery/acceptance/PROOF.json) has SHA256 `de1ffc5bddc391bc40debe37e71c746ce223c3ef7200d95b4a3040587bfe850d`.

Final independent records are at `631c09b16becc81abbed7b10a9c9a8a20dad768a`. The original ZIP 和 all 200 members are anchored at `001cf81b0152bed036981769801ce242e7b75250`, under `research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/`. Transfer accounting: **zero prior downloads, one hosted transfer, one member pass**. Final binding reused that pass without another download, archive pass, compiler, replay, or query.

Library delivery remains **PENDING ACTUAL SAVE** while native access is offline. Intended filename: `P196_CompatibleRightFourDefects_Verified_2026-12-23.zip`. Runtime application is unclaimed.

### Complete accepted Lean source

```lean
import P196.NeutralNineCap.CompatibleRightRootThird
import Lean

/-!
The accepted third-last options and the existing neutral charge law jointly
force a fourth non-nine coefficient. This applies at all three independent
roots and gives an automatic free RIGHT width bound at every original row.
The actual LEFT carry is retained throughout; no cap witness is constructed.
-/
namespace NeutralNineCompatiblePair
open NeutralNineLeftCharge Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false

private theorem existing_nines_charge :
    ∀ (n : Nat), alternatingSum (List.replicate n 9)=if n%2=0 then 0 else 9 := by
  run_tac
    let name := Lean.mkPrivateNameCore `P196.NeutralNineCap.Charge
      `NeutralNineCap.alternating_nines
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent name)))

/-- Reuse the original charge table at each independent root. -/
private theorem right_root_charge (C : Nat → Nat) (R : Nat → List Nat)
    (hR : NeutralNineCap.ReturningNeutralRightCap C R) (k : Fin 3) :
    alternatingSum (R (76*k.val))%11 =
      if (R (76*k.val)).length%2=0 then 8 else 1 := by
  have hW := NeutralNineCap.returning_neutral_constant_width C R hR
  have hp := NeutralNineCap.returning_neutral_positive_width C R hR
  have ht : 76*k.val<228 := by omega
  have hr := NeutralNineCap.returning_neutral_charge_table C R hW hp hR
    ⟨76*k.val,ht⟩
  have hm : (76*k.val)%76=0 := by omega
  have hw := hW (76*k.val) ht
  rw [←hw] at hr
  by_cases he : (R (76*k.val)).length%2=0
  · simpa [hm,he,NeutralNineCap.neutralEvenResidues,
      NeutralNineCap.neutralOddResidues] using hr
  · simpa [hm,he,NeutralNineCap.neutralEvenResidues,
      NeutralNineCap.neutralOddResidues] using hr

/-- Neither width parity admits a purely neutral prefix before any of the
twelve already-proved terminal triples. This is scalar charge arithmetic. -/
private theorem three_suffix_charge_impossible (n d u : Nat)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hr : alternatingSum (List.replicate n 9++[d,u,4])%11 =
      if (List.replicate n 9++[d,u,4]).length%2=0 then 8 else 1) : False := by
  rw [alternatingSum_append,existing_nines_charge] at hr
  simp only [List.length_append,List.length_replicate,
    List.length_cons,List.length_nil] at hr
  by_cases he : n%2=0
  · have hn : (n+3)%2≠0 := by omega
    rcases hu with rfl|rfl <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [he,hn,paritySign_mod,alternatingSum] at hr <;> omega
  · have hn : (n+3)%2=0 := by omega
    rcases hu with rfl|rfl <;>
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [he,hn,paritySign_mod,alternatingSum] at hr <;> omega

/-- Every compatible RIGHT root has at least four non-nine coefficients.
Both full neutral collars, the actual LEFT carries and all228 indexed edges
are inherited from the accepted compatible third-last theorem. -/
theorem compatible_right_root_four_defects (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (k : Fin 3) :
    4≤((R (76*k.val)).filter (fun x => decide (x≠9))).length := by
  obtain ⟨A,d,u,hu,hd,hroot⟩ := compatible_right_root_third_last P R hL hR k
  have hAn : A≠List.replicate A.length 9 := by
    intro hA
    have hr := right_root_charge (fun t => leftCarry (P t) t) R hR k
    rw [hroot,hA] at hr
    exact three_suffix_charge_impossible A.length d u hu hd hr
  have hcount : 0<(A.filter (fun x => decide (x≠9))).length := by
    apply Classical.byContradiction
    intro hn
    have hz : A.filter (fun x => decide (x≠9))=[] :=
      List.length_eq_zero_iff.mp (by omega)
    have hall : ∀ x ∈ A, x=9 := by
      intro x hx
      have hh := (List.filter_eq_nil_iff.mp hz) x hx
      simpa using hh
    exact hAn (List.eq_replicate_of_mem hall)
  have hdn : d≠9 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hun : u≠9 := by rcases hu with rfl|rfl <;> decide
  rw [hroot,List.filter_append]
  simp only [List.filter_cons,decide_eq_true hdn,decide_eq_true hun,
    decide_eq_true (show (4:Nat)≠9 by decide),ite_true,List.filter_nil,
    List.length_append,List.length_cons,List.length_nil]
  omega

/-- The actual returning RIGHT cap needs at least four free coefficients
at every row, with no separately assumed width or nonemptiness. -/
theorem compatible_right_width_ge_four (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (t : Nat) (ht : t<228) :
    4≤(R t).length := by
  have hf := compatible_right_root_four_defects P R hL hR ⟨0,by decide⟩
  have hzero : 4≤((R 0).filter (fun x => decide (x≠9))).length := by
    simpa using hf
  have hlen : 4≤(R 0).length :=
    Nat.le_trans hzero (List.length_filter_le _ _)
  rw [NeutralNineCap.returning_neutral_constant_width
    (fun t => leftCarry (P t) t) R hR t ht]
  exact hlen

#print axioms compatible_right_root_four_defects
#print axioms compatible_right_width_ge_four
end NeutralNineCompatiblePair
```

### Final proof record

```json
{
  "schema": "p196-compatible-right-four-defects-proof-v1",
  "status": "ACCEPTED_ALTERNATIVE_ALL_THREE_ROOT_COMPATIBLE_ARGUMENT",
  "module": "P196.NeutralNineCap.CompatibleRightFourDefects",
  "source": {
    "path": "lean/P196/NeutralNineCap/CompatibleRightFourDefects.lean",
    "sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5",
    "bytes": 5147
  },
  "mathematical_scope": {
    "premises": [
      "LeftCaps228 P",
      "ReturningNeutralRightCap (fun t => leftCarry (P t) t) R"
    ],
    "roots": [
      0,
      76,
      152
    ],
    "root_conclusion": "At least four coefficients unequal to nine in the SAME free RIGHT root word.",
    "all_row_conclusion": "Free RIGHT width at least four at every t<228.",
    "additional_width_nonempty_or_fixed_carry_premises": false
  },
  "prior_accepted_reuse": {
    "classification": "ALTERNATIVE_CHECKED_ALL_THREE_ROOT_COMPATIBLE_ARGUMENT",
    "first_discovery_claimed": false,
    "prior_root0_sparse_four_bound_accepted": true,
    "prior_right_width4_and_width5_exclusions_accepted": true,
    "prior_audit": {
      "commit": "ca6b7815c40d0ba70dcedf8bc9582846d258804a",
      "path": "research/checkpoints/13b-neutral-right-width45-prior-proof-recovery/AUDIT.json",
      "sha256": "988db309c67ca44071edb01561b15c8a0ad9b30679328fbf58c6ce7f8f55d45e"
    },
    "prior_right4_proof": {
      "commit": "a620be9ce2fd4e8940a9ce1197c845164fc273a9",
      "path": "research/checkpoints/13b-original-whole17413-bridge-recovery/RIGHT4_EXISTING_PROOF.json",
      "sha256": "15fcc7c9529100ae800d203fa1421348a9edc0029a033bc127ca95903917ea1b"
    },
    "prior_right5_proof": {
      "commit": "7122ad17b570bafc37995ef127cbd71604f80fce",
      "path": "research/checkpoints/13b-cloud-artifact-byte-recovery/exports/RightWidthFive/PROOF.json",
      "sha256": "c928294676caaf61abd9e440f7b48122219636f704e460dfec863cfccb9db0ed"
    },
    "new_combined_right4_right5_gate": "UNLAUNCHED_PRIOR_ACCEPTED_SCOPE_REUSED",
    "completed_new_query_journals": "Preserved as actual once-completed computations; novelty is not inferred."
  },
  "actual_gate": {
    "run_id": 51749471650,
    "job_id": 159978787580,
    "head": "88794b390c8c6f8dafb77aeeb2f3b3163f9bd293",
    "source_sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5",
    "object_sha256": "f22efcbbf35af77a4156d9d63b69143506b4bacd2ca8f9ddd06702059ee2a748",
    "object_bytes": 341440,
    "replay_key": "d560deade2c32a6ecfcbb1a5dd437a882e5fd1f3c372c52167db53e27e64d14e",
    "inventories": {
      "observed_axioms": {
        "NeutralNineCompatiblePair.compatible_right_root_four_defects": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "NeutralNineCompatiblePair.compatible_right_width_ge_four": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      "requested": [
        "NeutralNineCompatiblePair.compatible_right_root_four_defects",
        "NeutralNineCompatiblePair.compatible_right_width_ge_four"
      ]
    },
    "seconds": 116.60252021,
    "source_count": 183,
    "accepted_parent_count": 182
  },
  "official_phases": {
    "rules": "PASS",
    "build": "PASS",
    "kernel_replay": "PASS",
    "axioms": "PASS"
  },
  "axiom_inventories": {
    "observed_axioms": {
      "NeutralNineCompatiblePair.compatible_right_root_four_defects": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "NeutralNineCompatiblePair.compatible_right_width_ge_four": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    },
    "requested": [
      "NeutralNineCompatiblePair.compatible_right_root_four_defects",
      "NeutralNineCompatiblePair.compatible_right_width_ge_four"
    ]
  },
  "evidence": {
    "records_commit": "631c09b16becc81abbed7b10a9c9a8a20dad768a",
    "directory": "research/checkpoints/13b-compatible-right-four-defects-recovery/acceptance/",
    "final_manifest_sha256": "bcbdcfb75afacced3ccd5872914e5ad79227bfa6056843d86e6e2a0de17003af",
    "actual_byte_intake_sha256": "df5d71dbd81da08242f84889ffb7bba26405fa30811460666426663479a9ce38",
    "source_bindings_sha256": "10d75478ebabda92173b97d92477002cb0fe12b6ff4859c2fa3ba9fd5318878c",
    "report_selected_sha256": "45751c2051faa9d9dd0f4cb5471f79ae71e785c6e684e329673872dec5616e1b",
    "independent_peer_sha256": "ae99836ca4c94b0517410ef3ccebdec507aba2dedbe379cd48e289bf1df81fd2",
    "publisher_binding_sha256": "baba5d594c6c2df3ebbd58cd465df8bf10ea9381dc613dd01f3e6b69e831a3a6",
    "original_collector": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "001cf81b0152bed036981769801ce242e7b75250",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/MANIFEST.json",
      "sha256": "4cab7e8057843291f3c4fa86f2f113e1f7820b31a690eca53bc824f2d052ce19",
      "run_id": 51751944905,
      "job_id": 159986641544,
      "member_count": 200,
      "archive": {
        "bytes": 779631,
        "git_blob_sha1": "e0c22bc296a9f6be950d1c9b85909d6de5614f23",
        "name": "ORIGINAL_ARTIFACT.zip",
        "sha256": "4be66f835f6434ea4c69670f0d4821ed29c5976c726abc0de93ec7b18f3a4d4a"
      },
      "transport_accounting": {
        "previous_connector_transfers": 0,
        "same_immutable_artifact_id_and_sha256": true,
        "this_hosted_transfer": 1,
        "total_known_original_zip_transfers": 1
      },
      "sole_member_passes": 1
    },
    "original_report": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "001cf81b0152bed036981769801ce242e7b75250",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/verification.json",
      "bytes": 778831,
      "git_blob_sha1": "b1898c4b23155e7bfa0887ff45843fca1fa15f5b",
      "name": "verification.json",
      "sha256": "5ba60d8c95df5d8f2dbac040b9561e3cec0483f6c497d3facc798f1a3056ee97"
    },
    "original_object": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "001cf81b0152bed036981769801ce242e7b75250",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/objects/P196/NeutralNineCap/CompatibleRightFourDefects.olean",
      "bytes": 341440,
      "git_blob_sha1": "a815fe04a44ecf6b38a5ef6d9676b765fe4914bf",
      "name": "objects/P196/NeutralNineCap/CompatibleRightFourDefects.olean",
      "sha256": "f22efcbbf35af77a4156d9d63b69143506b4bacd2ca8f9ddd06702059ee2a748"
    },
    "original_source": {
      "repository": "taco-jpg/p196-algorithm",
      "commit": "001cf81b0152bed036981769801ce242e7b75250",
      "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/source/lean/P196/NeutralNineCap/CompatibleRightFourDefects.lean",
      "bytes": 5147,
      "git_blob_sha1": "96d9c465ceb1a8c14eac84c9d610be0b9057f6db",
      "name": "source/lean/P196/NeutralNineCap/CompatibleRightFourDefects.lean",
      "sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5"
    },
    "original_records": {
      "report": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/verification.json",
        "bytes": 778831,
        "git_blob_sha1": "b1898c4b23155e7bfa0887ff45843fca1fa15f5b",
        "name": "verification.json",
        "sha256": "5ba60d8c95df5d8f2dbac040b9561e3cec0483f6c497d3facc798f1a3056ee97"
      },
      "wrapper": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/wrapper_receipt.json",
        "bytes": 1227,
        "git_blob_sha1": "460d68570c3d851a8a93350786d30955ac8eeefd",
        "name": "wrapper_receipt.json",
        "sha256": "08417d9355ce5176a46880157d73685fa8592d8646861c42e30e4db09eb48155"
      },
      "input_check": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/input_check.json",
        "bytes": 36380,
        "git_blob_sha1": "abc645be5390c22542040c6fb414ebb558d9aa90",
        "name": "input_check.json",
        "sha256": "240ea74bdfee1a91d168c5cd186730bcebcee9e9707db6c14acbc386672d439a"
      },
      "inputs": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/inputs.json",
        "bytes": 63302,
        "git_blob_sha1": "7845b15a3993f28e1385aaa876efd180b13924c0",
        "name": "inputs.json",
        "sha256": "43c8ab8962d32c3a8d503e7ea5cad48b07eb2710cbdb708577fc81b0dd711bc5"
      },
      "gate_log": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/original/verification.log",
        "bytes": 5122,
        "git_blob_sha1": "36c13a22803832d2d05af5e7c8a26d8966d7c927",
        "name": "verification.log",
        "sha256": "6e819a97ee9974f3b497197e75fcd744ebd44aa25fbb6d6377fdee0e0cfad425"
      },
      "metadata": {
        "repository": "taco-jpg/p196-algorithm",
        "commit": "001cf81b0152bed036981769801ce242e7b75250",
        "path": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch04/four_defects_accepted01/ORIGINAL_API_METADATA.json",
        "bytes": 19483,
        "git_blob_sha1": "971e5ed5775349f2562d712a8778a8fa62fcfe70",
        "name": "ORIGINAL_API_METADATA.json",
        "sha256": "90020258afff473066cd49ae4dcccad148b6f5126b635b77226c72cbeeffb29c"
      }
    },
    "report_scope": "Exactly the 183 prepared imports, one selected module and two original inventories from the complete official report. Other unselected repository sources are not newly accepted by this record."
  },
  "prior_source_peer": {
    "status": "PASS_SOURCE_SEMANTICS_NEW_KERNEL_PENDING",
    "commit": "39454ba097e43c1e7683fa5c7f8a660ac6b18cc9",
    "path": "research/checkpoints/13b-compatible-right-four-defects/future/source01/reviews/cap_search_semantic_pending.json",
    "sha256": "f62af99594cd55455ecb51a7d50229aa2369604af5a6dd6331aa714e2d1cb8e0"
  },
  "prior_input_peer": {
    "commit": "166535e1e06cc6251a6e5375c9cb515ba348bf61",
    "path": "research/checkpoints/13b-compatible-right-four-defects-recovery/reviews/audit_prior_prelaunch_review.json",
    "sha256": "f2e80f7110d09c016500158655e26c4f8b863bd19eeff83de046eb3c1c25ad1a"
  },
  "accepted_parent": {
    "head": "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
    "closure_count": 182,
    "all_original_input_and_report_source_pins_equal": true,
    "proof": {
      "source_commit": "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
      "proof_commit": "98a6a1004acea4d441e4e7923c7883ff539e55f0",
      "proof_sha256": "1b97ec921b45592fc62ab5ee8b2b1b2594f46576487e32b3aabd8e454372dbc2",
      "manifest_sha256": "1d66a3fa449def05790288fc7db96a6c565c069161b92a6ee7e7d404cf09da6b",
      "actual_intake_sha256": "b11089880b257e19adce7e2c42e57e1df76c43eb33961f00c7e2164797f43332",
      "accepted_base_count": 182,
      "used_base_count": 182
    },
    "original_intake_reused_without_archive_pass": true,
    "actual_parent_replacements": 0,
    "recovery_targets": 0
  },
  "maintenance": {
    "conclusion": "failure",
    "cause": "python3 could not open tools/audit_checkpoints.py: [Errno 2] No such file or directory",
    "original_job_log": {
      "commit": "71412628e261cc05db94f080753d352846e45185",
      "path": "research/checkpoints/13b-compatible-right-four-defects-recovery/acceptance/cloud_pending/ORIGINAL_JOB_LOG.txt",
      "sha256": "34376bee94db3e39da411f9e7a14c2ff04472f19825f469b4c43ed307b3fd3a7"
    },
    "separate_from_official_verification": true
  },
  "preexecution_label_historical": "NOT_EXECUTED_NEW_TARGET_KERNEL_PENDING",
  "actual_acceptance_from": "Completed original official phases, object bytes, fresh replay 和 two original selected inventories.",
  "resources": {
    "cpu_affinity": [
      0
    ],
    "virtual_memory_limit_bytes": 8589934592,
    "per_process_cpu_limit_seconds": 1200,
    "per_native_process_wall_limit_seconds": 1210,
    "whole_gate_wall_limit_seconds": 19500
  },
  "policy_pins": {
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lean/lakefile.toml": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
    "lean/lake-manifest.json": "93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331",
    "lean/registry.json": "3a28ec38651f5bc7f52d0f16fcd6c70c0438019435dc7143790363c8087c7814"
  },
  "execution_during_final_binding": {
    "compiler": 0,
    "kernel_replay": 0,
    "source_functions": 0,
    "mathematical_query": 0,
    "normalizer": 0,
    "model": 0,
    "control": 0,
    "new_artifact_download": 0,
    "new_zip_member_pass": 0,
    "ref_activation": 0
  },
  "runtime_applied": false,
  "library_delivery": {
    "status": "PENDING_ACTUAL_SAVE_NATIVE_OFFLINE",
    "intended_filename": "P196_CompatibleRightFourDefects_Verified_2026-12-23.zip",
    "library_file_id": null,
    "version": null,
    "receipt": null
  },
  "P196_verdict": "UNRESOLVED"
}
```

### Independent final semantic binding

```json
{
  "schema": "p196-four-defects-final-independent-semantic-review-v1",
  "status": "PASS_ACTUAL_KERNEL_AND_ORIGINAL_RECORDS_BOUND",
  "reviewer": "audit_prior",
  "source": {
    "path": "lean/P196/NeutralNineCap/CompatibleRightFourDefects.lean",
    "sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5",
    "bytes": 5147
  },
  "prior_semantic_review": {
    "status": "PASS_SOURCE_SEMANTICS_NEW_KERNEL_PENDING",
    "commit": "39454ba097e43c1e7683fa5c7f8a660ac6b18cc9",
    "path": "research/checkpoints/13b-compatible-right-four-defects/future/source01/reviews/cap_search_semantic_pending.json",
    "sha256": "f62af99594cd55455ecb51a7d50229aa2369604af5a6dd6331aa714e2d1cb8e0"
  },
  "prior_protected_input_review": {
    "commit": "166535e1e06cc6251a6e5375c9cb515ba348bf61",
    "path": "research/checkpoints/13b-compatible-right-four-defects-recovery/reviews/audit_prior_prelaunch_review.json",
    "sha256": "f2e80f7110d09c016500158655e26c4f8b863bd19eeff83de046eb3c1c25ad1a"
  },
  "scope": {
    "premises": [
      "LeftCaps228 P",
      "ReturningNeutralRightCap (fun t => leftCarry (P t) t) R"
    ],
    "roots": [
      0,
      76,
      152
    ],
    "root_conclusion": "At least four coefficients unequal to nine in the SAME free RIGHT root word.",
    "all_row_conclusion": "Free RIGHT width at least four at every t<228.",
    "additional_width_nonempty_or_fixed_carry_premises": false
  },
  "source_findings_reconfirmed": [
    "Accepted third-last endpoint supplies the SAME R(76*k.val)=A++[d,u,4] with the complete six-by-two alternatives; no terminal option is discarded.",
    "AutomaticWidth supplies constant positive width directly from the exact ReturningNeutralRightCap premise; all-phase charge specializes to each independent root using its actual index and original228 return.",
    "Charge.alternating_nines is reused through the exact Lean4.19 mkPrivateNameCore convention and its whole-forall type. Existing alternatingSum_append uses Int subtraction and the length parity sign, so no Nat-subtraction interpretation is introduced.",
    "For even prefix length the full width is odd and its charge target is1; for odd prefix length the full width is even and its charge target is8. Both source branches retain the same d,u and reduce to incompatible scalar residues for all admitted terminal options.",
    "An empty non-nine filter forces every A coefficient to equal9 by the verified List.filter_eq_nil_iff API; List.eq_replicate_of_mem gives the exact all-nine word contradicted by the charge argument.",
    "Both terminal choices d,u differ from9 and the literal4 differs from9. List.filter_append/filter_cons count these three positions plus the positive preceding count, preserving repeated coefficients as separate positions.",
    "List.length_filter_le and the accepted constant-width equality transfer the root0 lower bound to every original row without claiming four defects at non-root rows."
  ],
  "actual_gate": {
    "run_id": 51749471650,
    "job_id": 159978787580,
    "head": "88794b390c8c6f8dafb77aeeb2f3b3163f9bd293",
    "source_sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5",
    "object_sha256": "f22efcbbf35af77a4156d9d63b69143506b4bacd2ca8f9ddd06702059ee2a748",
    "object_bytes": 341440,
    "replay_key": "d560deade2c32a6ecfcbb1a5dd437a882e5fd1f3c372c52167db53e27e64d14e",
    "inventories": {
      "observed_axioms": {
        "NeutralNineCompatiblePair.compatible_right_root_four_defects": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "NeutralNineCompatiblePair.compatible_right_width_ge_four": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      "requested": [
        "NeutralNineCompatiblePair.compatible_right_root_four_defects",
        "NeutralNineCompatiblePair.compatible_right_width_ge_four"
      ]
    },
    "seconds": 116.60252021,
    "source_count": 183,
    "accepted_parent_count": 182
  },
  "actual_byte_intake_sha256": "df5d71dbd81da08242f84889ffb7bba26405fa30811460666426663479a9ce38",
  "accepted_parent": {
    "head": "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
    "closure_count": 182,
    "all_original_input_and_report_source_pins_equal": true,
    "proof": {
      "source_commit": "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
      "proof_commit": "98a6a1004acea4d441e4e7923c7883ff539e55f0",
      "proof_sha256": "1b97ec921b45592fc62ab5ee8b2b1b2594f46576487e32b3aabd8e454372dbc2",
      "manifest_sha256": "1d66a3fa449def05790288fc7db96a6c565c069161b92a6ee7e7d404cf09da6b",
      "actual_intake_sha256": "b11089880b257e19adce7e2c42e57e1df76c43eb33961f00c7e2164797f43332",
      "accepted_base_count": 182,
      "used_base_count": 182
    },
    "original_intake_reused_without_archive_pass": true,
    "actual_parent_replacements": 0,
    "recovery_targets": 0
  },
  "qualification": "The exact reviewed source is now bound to its original successful official build, fresh kernel replay and two standard inventories. The conclusion is a compatible-cap necessity at all three roots, plus a constant-width consequence for all original rows. This binding makes no first-discovery or exhaustive-prior-coverage claim and constructs no cap witness.",
  "execution": {
    "compiler": 0,
    "kernel_replay": 0,
    "source_functions": 0,
    "mathematical_query": 0,
    "normalizer": 0,
    "model": 0,
    "control": 0,
    "new_artifact_download": 0,
    "new_zip_member_pass": 0,
    "ref_activation": 0
  },
  "final_proof_publication_owner": "publication_audit",
  "P196_verdict": "UNRESOLVED"
}
```

### Exact original wrapper

```json
{
  "status": "PASS",
  "exit_code": 0,
  "seconds": 116.60252021,
  "command": [
    "/usr/bin/python3",
    "/home/runner/work/p196-algorithm/p196-algorithm/tools/verify.py",
    "--changed",
    "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
    "--report-json",
    "/home/runner/work/_temp/13b-compatible-right-four-defects/verification.json"
  ],
  "cpu_affinity": [
    0
  ],
  "virtual_memory_limit_bytes": 8589934592,
  "per_process_cpu_limit_seconds": 1200,
  "per_native_process_wall_limit_seconds": 1210,
  "whole_gate_wall_limit_seconds": 19500,
  "official_verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
  "official_report_sha256": "5ba60d8c95df5d8f2dbac040b9561e3cec0483f6c497d3facc798f1a3056ee97",
  "log_sha256": "6e819a97ee9974f3b497197e75fcd744ebd44aa25fbb6d6377fdee0e0cfad425",
  "objects": {
    "P196.NeutralNineCap.CompatibleRightFourDefects": {
      "source_sha256": "c0d92cb9d77376df08f6e41846794f2d3a015a0a5209ab5d265d581b8f3b0db5",
      "object_exists": true,
      "object_sha256": "f22efcbbf35af77a4156d9d63b69143506b4bacd2ca8f9ddd06702059ee2a748",
      "object_bytes": 341440
    }
  },
  "native_attempt_status": "NOT_EXECUTED_NEW_TARGET_KERNEL_PENDING"
}
```

### Exact original official gate log

```text
[rules] reading registries and source files
[rules] hashed 1000 source files
[rules] hashed 2000 source files
[rules] hashed 3000 source files
[rules] hashed 4000 source files
[rules] hashed 5000 source files
[rules] hashed 6000 source files
[rules] scanned 1000/6729 source files
[rules] scanned 2000/6729 source files
[rules] scanned 3000/6729 source files
[rules] scanned 4000/6729 source files
[rules] scanned 5000/6729 source files
[rules] scanned 6000/6729 source files
[rules] 6729 Lean files, 553 projects, OK
[changed] against 01cd5d7b3e8f81500cc3fdb48a33790ed451ee84: 1 new/changed Lean file(s), 0 removed module(s); building 1 module(s); auditing 1 project(s)
[build] up to 1 Lean file(s) at a time
nting.returning_left_constant_width' depends on axioms: [propext, Quot.sound]
info: ././././P196/UniformCapAccounting/AutomaticWidth.lean:114:0: 'N76UniformCapAccounting.returning_right_all_phase_charge_automatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: ././././P196/UniformCapAccounting/AutomaticWidth.lean:115:0: 'N76UniformCapAccounting.returning_left_all_phase_charge_automatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: ././././P196/UniformCapAccounting/AutomaticWidth.lean:116:0: 'N76UniformCapAccounting.checked_right_all_phase_charge_automatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: ././././P196/UniformCapAccounting/AutomaticWidth.lean:117:0: 'N76UniformCapAccounting.checked_left_all_phase_charge_automatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ℹ [181/184] Built P196.NeutralNineCap.CompatiblePair17413
info: ././././P196/NeutralNineCap/CompatiblePair17413.lean:131:0: 'NeutralNineCompatiblePair.collar_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/NeutralNineCap/CompatiblePair17413.lean:132:0: 'NeutralNineCompatiblePair.first228_of_compatible_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/NeutralNineCap/CompatiblePair17413.lean:133:0: 'NeutralNineCompatiblePair.compatible_caps_no_prefix17413' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/NeutralNineCap/CompatiblePair17413.lean:134:0: 'NeutralNineCompatiblePair.no_compatible_right_of_prefix17413' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
⚠ [182/184] Built P196.NeutralNineCap.AutomaticWidth
warning: ././././P196/NeutralNineCap/AutomaticWidth.lean:65:14: `List.length_eq_zero` has been deprecated: use `List.length_eq_zero_iff` instead
warning: ././././P196/NeutralNineCap/AutomaticWidth.lean:74:8: `List.length_eq_zero` has been deprecated: use `List.length_eq_zero_iff` instead
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:101:0: 'NeutralNineCap.returning_neutral_step_width' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:102:0: 'NeutralNineCap.returning_neutral_constant_width' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:103:0: 'NeutralNineCap.returning_neutral_root_nonempty' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:104:0: 'NeutralNineCap.returning_neutral_positive_width' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:105:0: 'NeutralNineCap.returning_neutral_rows_nonempty' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:106:0: 'NeutralNineCap.returning_neutral_actual_opposition' depends on axioms: [propext, Quot.sound]
info: ././././P196/NeutralNineCap/AutomaticWidth.lean:107:0: 'NeutralNineCap.returning_neutral_all_phase_charge_automatic' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [183/184] Built P196.NeutralNineCap.CompatibleRightRootThird
info: ././././P196/NeutralNineCap/CompatibleRightRootThird.lean:100:0: 'NeutralNineCompatiblePair.compatible_right_root_third_last' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/NeutralNineCap/CompatibleRightRootThird.lean:101:0: 'NeutralNineCompatiblePair.compatible_right_width_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [184/184] Built P196.NeutralNineCap.CompatibleRightFourDefects
info: ././././P196/NeutralNineCap/CompatibleRightFourDefects.lean:113:0: 'NeutralNineCompatiblePair.compatible_right_root_four_defects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: ././././P196/NeutralNineCap/CompatibleRightFourDefects.lean:114:0: 'NeutralNineCompatiblePair.compatible_right_width_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
[build] OK
[kernel replay] 1 module(s); 0 unchanged since lean4checker last accepted them; 1 to re-check
[kernel replay] 1 chunk(s) of up to 1 modules, 1 at a time, budget 270 min
[kernel replay] 1/1 re-checked, 0.0 min
[kernel replay] 1 module(s) re-checked by lean4checker in 0.0 min
[axioms] 2 endpoints checked
ALL CHECKS PASSED (changed files only, against 01cd5d7b3e8f81500cc3fdb48a33790ed451ee84)
```

