## Accepted: original First228 has no five-cell lap root

The unchanged official gate accepted the repaired WidthFive module. For `Q : Nat → List Nat`, `N228Construction.First228 Q`, 和 any independently indexed `k : Fin 3`, the hypothesis `(Q (76*k.val)).length = 5` implies `False`. The three roots are 0, 76, 和 152, with the actual closing edge 227→0 retained.

The proof first applies the accepted root-head 和 three-cell suffix necessities. These cover exactly 684 possible full words `[h,a,d,u,4]`: `h ∈ {8,17,18}`, `a < 19`, `d ∈ {1,3,5,10,12,14}`, 和 `u ∈ {1,10}`. The new axiom-free finite certificate rejects every word through eight complete literal `Accept` steps, including both original borders. The once-completed exploratory query is preserved; this acceptance used the official Lean build 和 fresh checker replays without repeating that query.

This concerns original full physical words. The earlier accepted neutral RIGHT width-five exclusion has a separate premise 和 remains credited to its original proof. No actual 196 orbit-entry equality, First228 witness, runtime update, or global P196 conclusion is claimed. **P196 remains UNRESOLVED.**

### Actual gate 和 original evidence

| Record | Exact binding |
| --- | --- |
| Hosted run / job | 51747189692 / 159971491038 |
| Actual head | `38786febbba87ad8f464306188d9316484410380` |
| Strict verification | PASS, 80.37523590799998 seconds |
| Source | `b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec` |
| New object | `b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a`, 353728 bytes |
| Closure | 79 selected sources: 77 accepted base parents, one exact recovered OpeningHeads module, one new module |
| Original artifact | 100 members, two actual objects, two fresh checker replays, seven printed inventories |
| Finite endpoint | `N228WidthFiveSuffix.all_candidates_rejected`, no axioms |
| Full report | `3b710b4859f6d464b3f7792b84dd8d4f99d94835e40564b0974121e90b74f8db` |
| Final manifest | `27da79b0389d597435d57f291a69018454d90543009c6b9848186a58f0a60b6d` |
| Final PROOF | `9af6a4c11f77ab25e774758b331088ad8dd252838a17d70cb53f2c7712513b8d` |

Official verification 和 tooling regression steps succeeded. The later maintenance step failed because `tools/audit_checkpoints.py` was absent; that failure remains explicit. Protected verifier, source checker, toolchain, registry policy, 和 resource limits stayed unchanged.

The first failed run is preserved with its complete 99-member byte binding. Only the ambiguous `Frame` parameter was fully qualified, with its recorded line wrap. Independent semantic 和 repair reviews remain verbatim. The final original-record binder authored that narrow repair; the publisher separately checked 109 record identities 和 conditions. The historical wrong source-review path is resolved to its exact original peer without changing the input bytes.

Original transport accounting is explicit: one connector transfer plus one reviewed collector transfer of the same immutable artifact, one member pass, 和 zero additional transfers or member passes during final binding. Library delivery remains pending; no new Library save is claimed.

Complete accepted originals: https://github.com/taco-jpg/p196-algorithm/tree/6c21bcc743203e4db1a31265017e4725c2ce23ec/research/checkpoints/13b-original-width5-suffix3-recovery/acceptance
Final proof records: https://github.com/taco-jpg/p196-algorithm/tree/20def64a7a1b0be29a1190eaf82e6868e8c7660d/research/checkpoints/13b-original-width5-suffix3-recovery/acceptance

### Complete accepted source

```lean
import P196.N228ClosingTail.RootSuffixThird
import P196.N228ReturningRootPairs.OpeningHeads
import P196.N76DeterministicSuccessor.WidthControl

/-!
Finite exclusion of original full-word width five. The executable step
checks the complete existing literal Accept predicate, including the exact
left and right borders. Cropping alone is never treated as acceptance.
The original First228 consumer retains all three independent roots and
the actual closing edge227->0.
-/
namespace N228WidthFiveSuffix
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (Q Z : List Nat) : Decidable (Accept f Q Z) := by
  unfold Accept bounded
  infer_instance

def crop (t : Nat) (Q : List Nat) : List Nat :=
  ((frameWindow (tableFrame t) Q).drop (tableFrame t).targetLeft.length).take Q.length

def step (t : Nat) (Q : List Nat) : Option (List Nat) :=
  if Accept (tableFrame t) Q (crop t Q) then some (crop t Q) else none

private theorem crop_of_accept (t : Nat) (ht : t<76) (Q Z : List Nat)
    (h : Accept (tableFrame t) Q Z) : crop t Q=Z := by
  have ho := (table_accept_iff_original t ht Q Z).mp h
  have hz : Z.length=Q.length := accepted_width_eq t (by omega) Q Z ho
  unfold crop
  rw [h.2.2.1,←hz]
  simp only [List.append_assoc,List.drop_left,List.take_left]

/-- Every actual accepted original edge follows the complete literal step. -/
theorem step_of_accept (t : Nat) (ht : t<76) (Q Z : List Nat)
    (h : Accept (tableFrame t) Q Z) : step t Q=some Z := by
  have hz := crop_of_accept t ht Q Z h
  simp only [step,hz,if_pos h]

def execute : Nat → Nat → List Nat → Option (List Nat)
  | _,0,Q => some Q
  | t,n+1,Q =>
    match step t Q with
    | none => none
    | some Z => execute (t+1) n Z

/-- No source width or free carry is assumed in this soundness implication. -/
theorem execute_follows (n : Nat) : ∀ (t : Nat), t+n≤76 →
    ∀ Q : Nat → List Nat,
    (∀ i, t≤i → i<t+n → Accept (tableFrame i) (Q i) (Q (i+1))) →
    execute t n (Q t)=some (Q (t+n)) := by
  induction n with
  | zero =>
    intro t ht Q he
    simp only [execute,Nat.add_zero]
  | succ n ih =>
    intro t ht Q he
    have hs := step_of_accept t (by omega) (Q t) (Q (t+1))
      (he t (by omega) (by omega))
    simp only [execute,hs]
    have hr := ih (t+1) (by omega) Q
      (fun i hi hi' => he i (by omega) (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using hr

/-- All684 roots allowed by the accepted original head and three-cell
suffix necessities fail within the first eight literal edges. -/
theorem all_candidates_rejected :
    ∀ a∈([8,17,18] : List Nat), ∀ b : Fin 19,
    ∀ d∈([1,3,5,10,12,14] : List Nat),
    ∀ u∈([1,10] : List Nat),
    execute 0 8 [a,b.val,d,u,4]=none := by
  decide +kernel

private theorem two_coefficients (A : List Nat) (h : A.length=2) :
    ∃ a b, A=[a,b] := by
  cases A with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b T =>
      have ht : T=[] := List.length_eq_zero.mp (by
        simp only [List.length_cons] at h
        omega)
      exact ⟨a,b,by rw [ht]⟩

/-- Original First228 has no five-cell root at any independent lap root.
The proof uses the real incoming closing edge through RootSuffixThird,
then checks the same outgoing physical word through its first eight edges. -/
theorem first228_no_width_five_root (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (hw : (Q (76*k.val)).length=5) : False := by
  have hk : 76*k.val<228 := by omega
  obtain ⟨A,d,u,hu,hd,hQ⟩ := N228ClosingTail.first228_root_third_last
    Q h k (by omega)
  have hA : A.length=2 := by
    rw [hQ] at hw
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨a,b,hA⟩ := two_coefficients A hA
  have hword : Q (76*k.val)=[a,b,d,u,4] := by
    simpa only [hA,List.cons_append,List.nil_append] using hQ
  have hh := N228ReturningRootPairs.OpeningHeads.first228_root_head
    Q h k a [b,d,u,4] hword
  have hb : b<19 := by
    have hz := N228Construction.first228_seams_bounded Q h
      (76*k.val) hk b (by rw [hword]; simp)
    omega
  have haMem : a∈([8,17,18] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
  have hdMem : d∈([1,3,5,10,12,14] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hd
  have huMem : u∈([1,10] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hu
  have hn := all_candidates_rejected a haMem ⟨b,hb⟩ d hdMem u huMem
  let Qk : Nat → List Nat := fun t => Q ((76*k.val+t)%228)
  have hl := (literal_first228_iff_original Q).mpr h
  have he : ∀ t, t<76 → Accept (tableFrame t) (Qk t) (Qk (t+1)) := by
    intro t ht
    have ht' : 76*k.val+t<228 := by omega
    have hm : (76*k.val+t)%76=t := by omega
    have hv := hl (76*k.val+t) ht'
    simpa only [Qk,hm,Nat.add_assoc] using hv
  have hf := execute_follows 8 0 (by decide) Qk
    (fun t _ ht => he t (by omega))
  have hr : Qk 0=[a,b,d,u,4] := by
    simpa only [Qk,Nat.add_zero,Nat.mod_eq_of_lt hk] using hword
  rw [hr,hn] at hf
  contradiction

#print axioms step_of_accept
#print axioms execute_follows
#print axioms all_candidates_rejected
#print axioms first228_no_width_five_root
end N228WidthFiveSuffix

```

### Final PROOF

```json
{
  "schema": "p196-original-widthfive-final-proof-v1",
  "status": "FULLY_ACCEPTED_ORIGINAL_SOURCE_OBJECT_REPLAY_AXIOM_AND_PEER_BOUND",
  "P196_verdict": "UNRESOLVED",
  "scope": "Original N228Construction.First228 Q has no full physical word of length5 at any independent root Q(76*k.val), k:Fin3. Accepted head/third-last necessities reduce to the kernel-checked684 candidates over8 actual edges. No neutral free-cap width claim, seed196-entry certificate or global P196 conclusion is asserted.",
  "theorem": {
    "module": "P196.N228WidthFiveSuffix.WidthFive",
    "path": "lean/P196/N228WidthFiveSuffix/WidthFive.lean",
    "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
    "endpoint": "N228WidthFiveSuffix.first228_no_width_five_root",
    "hypotheses": [
      "Q : Nat → List Nat",
      "N228Construction.First228 Q",
      "k : Fin 3",
      "(Q (76*k.val)).length = 5"
    ],
    "conclusion": "False",
    "independent_roots": [
      0,
      76,
      152
    ],
    "true_closing_edge_retained": true,
    "finite_certificate": {
      "endpoint": "N228WidthFiveSuffix.all_candidates_rejected",
      "roots": 684,
      "edges": 8,
      "heads": [
        8,
        17,
        18
      ],
      "second_values": "Fin19",
      "third_values": [
        1,
        3,
        5,
        10,
        12,
        14
      ],
      "fourth_values": [
        1,
        10
      ],
      "last": 4,
      "full_literal_Accept_with_both_borders": true,
      "axioms": []
    },
    "not_claimed": [
      "neutral free-cap width exclusion",
      "actual196 orbit-entry equality",
      "existence of First228",
      "global P196 conclusion"
    ]
  },
  "actual": {
    "run_id": 51747189692,
    "job_id": 159971491038,
    "head": "38786febbba87ad8f464306188d9316484410380",
    "strict_seconds": 80.37523590799998,
    "official": "SUCCESS",
    "tooling": "SUCCESS",
    "later_maintenance": "FAILURE: tools/audit_checkpoints.py absent",
    "job_sha256": "376c032a5a11d9140bf558ae8aaf2afec17ce25578682c5b7502b325be91d9ea"
  },
  "official_phases": {
    "axioms": {
      "endpoint_entries_checked": 7,
      "errors": [],
      "status": "passed"
    },
    "build": {
      "returncode": 0,
      "selected_module_count": 2,
      "status": "passed"
    },
    "kernel_replay": {
      "accepted_module_keys": {
        "P196.N228ReturningRootPairs.OpeningHeads": "23ddd33679a9ddec2d94e393d25ebe64236a142612dccc4da5b13e313d360cdd",
        "P196.N228WidthFiveSuffix.WidthFive": "2a2cf113934bc19bf3f18a53bb9909ed636f09c9879ed877ff535f509bd82a77"
      },
      "accepted_unchanged_count": 0,
      "batch_size": 1,
      "errors": [],
      "incomplete_count": 0,
      "module_count": 2,
      "requested_replay_count": 2,
      "status": "passed"
    },
    "rules": {
      "errors": [],
      "status": "passed"
    }
  },
  "original_objects": [
    {
      "module": "P196.N228ReturningRootPairs.OpeningHeads",
      "source_sha256": "8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0",
      "object_exists": true,
      "object_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "object_bytes": 251192,
      "member_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "member_bytes": 251192,
      "git_blob_sha1": "263c97733294df9d062e980c8dc65ec2f95d55cf",
      "exact": true
    },
    {
      "module": "P196.N228WidthFiveSuffix.WidthFive",
      "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
      "object_exists": true,
      "object_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "object_bytes": 353728,
      "member_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "member_bytes": 353728,
      "git_blob_sha1": "fc41dfae638c1a65c478705418a9e99ac5965653",
      "exact": true
    }
  ],
  "original_fresh_replays": {
    "P196.N228ReturningRootPairs.OpeningHeads": "23ddd33679a9ddec2d94e393d25ebe64236a142612dccc4da5b13e313d360cdd",
    "P196.N228WidthFiveSuffix.WidthFive": "2a2cf113934bc19bf3f18a53bb9909ed636f09c9879ed877ff535f509bd82a77"
  },
  "original_axiom_inventories": [
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.literal_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.original_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.first228_root_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.step_of_accept",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.execute_follows",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.all_candidates_rejected",
      "axioms": [],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.first228_no_width_five_root",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    }
  ],
  "source_closure": {
    "selected": 79,
    "unchanged_accepted_base_parents": 77,
    "recovered_accepted_OpeningHeads": 1,
    "new_module": 1,
    "source_bindings_sha256": "e18c96ee5d0d49de0fe08cba2c159b38538f887676a859a4e6ebe32f0d5e1f70",
    "original_inputs_sha256": "50ea91b0c0374899eb2418c98fa84de4d45e0b832a82011fa22bf23a291a58bd",
    "full_report_source_map": 6730
  },
  "evidence": {
    "commit": "6c21bcc743203e4db1a31265017e4725c2ce23ec",
    "directory": "research/checkpoints/13b-original-width5-suffix3-recovery/acceptance/",
    "final_manifest_sha256": "27da79b0389d597435d57f291a69018454d90543009c6b9848186a58f0a60b6d",
    "intake_sha256": "182967234ec437bd18041ae4c8e85f5c07f969fbfcc8c1875ce72ea02e5fcf75",
    "report_sha256": "3b710b4859f6d464b3f7792b84dd8d4f99d94835e40564b0974121e90b74f8db",
    "log_sha256": "cb0f41491d8afc1899e207716550b617eeb8deb7f815d243d1e00b7f99387d60",
    "wrapper_sha256": "e27e089c571ee32bd967f94e3a7ffc0bcf724f7ece827d655e513b346cc437a7",
    "original_member_inventory_sha256": "ba6890f6c39207a329147517ac0ca6d3693f14b9c02a471e06493b94ceabab6d",
    "members": 100,
    "collector_origin": {
      "commit": "80f999bc0e90a5847a409b6ec60db3ae9ea19583",
      "directory": "research/checkpoints/13b-original-artifact-byte-intake/actual/batch03/",
      "accepted_manifest": "ba6890f6c39207a329147517ac0ca6d3693f14b9c02a471e06493b94ceabab6d",
      "failed_manifest": "5dd9223f8ff1f3c9a98db4246ce0d4026862df26d0bb3102102b09914b8166b2",
      "collector_run": 51750012545
    },
    "original_artifact": {
      "id": 17833821269,
      "bytes": 684839,
      "git_blob_sha1": "583a5cae4c602dd989f571b2b08b0f00e2acac19",
      "name": "ORIGINAL_ARTIFACT.zip",
      "sha256": "caf11b2c03e953bb2c39e353e61e45c8d13cb821cdf562606e0cd1069b65d96e"
    }
  },
  "reviews": {
    "independent_semantic": {
      "commit": "b756794943fb015db1550f44e344c36d4eb24719",
      "path": "research/checkpoints/13b-original-width5-suffix3/future/lean01/reviews/audit_prior_semantic_pending.json",
      "sha256": "ace8dfdfe7a9f2f5f04adb0e403f895b1b5b92cc88d17498e8fae11bcf2be3dd"
    },
    "independent_repair": {
      "commit": "57e4f34fb4c1b304e6ec8337f603d0299a7fc676",
      "sha256": "b45d653d0453cf4fc12dd4403295718b6baa2317fa3788e73f65c0ae23f82185",
      "path": "research/checkpoints/13b-original-width5-suffix3-recovery/reviews/audit_prior_repair02_review.json"
    },
    "final_original_record_binding": {
      "commit": "6c21bcc743203e4db1a31265017e4725c2ce23ec",
      "path": "research/checkpoints/13b-original-width5-suffix3-recovery/acceptance/cap_search_semantic_final_review.json",
      "sha256": "bc576372d0391091f3241782b4749564e9f517ff7e111319de64f6df9c3025ca",
      "role": "repair author and original-record binder; independent source peers are retained separately"
    },
    "publisher_final_binding": {
      "path": "research/checkpoints/13b-original-width5-suffix3-recovery/acceptance/PUBLISHER_FINAL_BINDING.json",
      "sha256": "65b186dbbab1ef6bd772d7c86731dc3d2e5de732983d0c58fd8730bf4ca2ff80",
      "checks": 109
    }
  },
  "history": {
    "original_source_sha256": "6f8d5d5d84a8aa7081a2ad1b90c4549b9962ac3764dda1e77143b7d12e8b68f5",
    "repair": "Only fully qualify the existing literal Frame parameter, with its recorded line wrap.",
    "first_failure_run": 51742801293,
    "first_failure_members": 99,
    "first_failure_target_object_absent": true,
    "first_failure_replay_and_audits_unreached": true,
    "first_failure_byte_binding_sha256": "8d7951061b49de032a05ba17f8a35cfd5fae36b9d7c5dac535d0fd53abb844c7",
    "original_684_query": "Completed once and preserved at ebb7e9cf9fdee9426dc1742b1e083a88a0a48907; never repeated here.",
    "original_query_transitions": 3764,
    "source_review_locator_correction": {
      "old": "research/checkpoints/13b-original-width5-suffix3-recovery/reviews/audit_prior_semantic_pending.json",
      "actual": "research/checkpoints/13b-original-width5-suffix3/future/lean01/reviews/audit_prior_semantic_pending.json",
      "commit": "b756794943fb015db1550f44e344c36d4eb24719",
      "sha256": "ace8dfdfe7a9f2f5f04adb0e403f895b1b5b92cc88d17498e8fae11bcf2be3dd",
      "original_input_unchanged": true
    },
    "historical_status_labels_preserved": true
  },
  "transport": {
    "previous_connector_transfers": 1,
    "same_immutable_artifact_id_and_sha256": true,
    "this_hosted_transfer": 1,
    "total_known_original_zip_transfers": 2
  },
  "original_member_passes": 1,
  "additional_transfers_or_member_passes": 0,
  "runtime_applied": false,
  "library_delivery": "PENDING_ACTUAL_MATERIALIZATION_AND_LIBRARY_SAVE"
}

```

### Publisher final binding

```json
{
  "schema": "p196-original-widthfive-publisher-final-binding-v1",
  "status": "PASS",
  "reviewer": "publication_audit",
  "accepted_record_commit": "6c21bcc743203e4db1a31265017e4725c2ce23ec",
  "actual": {
    "run_id": 51747189692,
    "job_id": 159971491038,
    "head": "38786febbba87ad8f464306188d9316484410380",
    "strict_seconds": 80.37523590799998,
    "official": "SUCCESS",
    "tooling": "SUCCESS",
    "later_maintenance": "FAILURE: tools/audit_checkpoints.py absent",
    "job_sha256": "376c032a5a11d9140bf558ae8aaf2afec17ce25578682c5b7502b325be91d9ea"
  },
  "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
  "checks_passed": 109,
  "checks": [
    "exact source",
    "one complete recorded Frame inverse",
    "actual head",
    "79 selected sources",
    "100 original members",
    "source P196.Agent2SaturatedProfile.ExteriorCharge",
    "source P196.Drafts.Agent120NeutralBandCalibration.A120Base",
    "source P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
    "source P196.Drafts.Agent120NeutralBandCalibration.A120Template",
    "source P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
    "source P196.LatticeBand.Band",
    "source P196.LatticeBand.Cert",
    "source P196.LatticeBand.Digits",
    "source P196.LatticeBand.Pairs",
    "source P196.LatticeBand.Step",
    "source P196.MovingWall.Cert",
    "source P196.MovingWall.Norm",
    "source P196.MovingWall.Step",
    "source P196.N152CarrySeparation.CarrySeparation",
    "source P196.N152CarrySeparation.NeutralEvenBarrier",
    "source P196.N152CarrySeparation.NeutralRunInverse",
    "source P196.N152CarrySeparation.PhaseSevenCutJoin",
    "source P196.N152CarrySeparation.PhaseSevenRenewalHead",
    "source P196.N152CarrySeparation.PhaseSevenTwelve",
    "source P196.N152CarrySeparation.RenewalPrefixBarrier",
    "source P196.N152CarrySeparation.SevenFrameConstruct",
    "source P196.N152CarrySeparation.SevenFrameEntry",
    "source P196.N152CarrySeparation.SevenFrameLiteralBridge",
    "source P196.N152CarrySeparation.ShortRenewalGate",
    "source P196.N152CarrySeparation.TerminalPrefixConstruct",
    "source P196.N152CarrySeparation.TerminalPrefixProduct",
    "source P196.N152CarrySeparation.TraceExit",
    "source P196.N152CarrySeparation.TwoColumnJoin",
    "source P196.N152CarrySeparation.WidthEighteenRepair",
    "source P196.N228ClosingPrefix.Core",
    "source P196.N228ClosingTail.RootSuffix",
    "source P196.N228ClosingTail.RootSuffixThird",
    "source P196.N228CycleLift.PhaseReduction",
    "source P196.N228CycleLift.Target",
    "source P196.N228ReturningRootPairs.OpeningHeads",
    "source P196.N228WidthFiveSuffix.WidthFive",
    "source P196.N76AssemblyMod11.Core",
    "source P196.N76AssemblyMod11.Data",
    "source P196.N76CycleLift.Acceptance",
    "source P196.N76CycleLift.Assembly",
    "source P196.N76CycleLift.BorderBlock00",
    "source P196.N76CycleLift.BorderBlock01",
    "source P196.N76CycleLift.BorderBlock02",
    "source P196.N76CycleLift.BorderBlock03",
    "source P196.N76CycleLift.BorderBlock04",
    "source P196.N76CycleLift.BorderBlock05",
    "source P196.N76CycleLift.BorderBlock06",
    "source P196.N76CycleLift.BorderBlock07",
    "source P196.N76CycleLift.BorderBlock08",
    "source P196.N76CycleLift.BorderBlock09",
    "source P196.N76CycleLift.BorderBlock10",
    "source P196.N76CycleLift.BorderBlock11",
    "source P196.N76CycleLift.BorderBlock12",
    "source P196.N76CycleLift.BorderBlock13",
    "source P196.N76CycleLift.BorderBlock14",
    "source P196.N76CycleLift.BorderBlock15",
    "source P196.N76CycleLift.BorderBlock16",
    "source P196.N76CycleLift.BorderBlock17",
    "source P196.N76CycleLift.BorderBlock18",
    "source P196.N76CycleLift.BorderChecks",
    "source P196.N76CycleLift.BorderData",
    "source P196.N76CycleLift.BorderFacts",
    "source P196.N76CycleLift.Junction",
    "source P196.N76CycleLift.Lift",
    "source P196.N76CycleLift.Normalization",
    "source P196.N76CycleLift.PhaseFacts",
    "source P196.N76CycleLift.VariableAcceptance",
    "source P196.N76CycleLift.VariableLift",
    "source P196.N76CycleLift.VariableWindow",
    "source P196.N76CycleLift.Window",
    "source P196.N76DeterministicSuccessor.WidthControl",
    "source P196.N76LiteralBridge.Adapter",
    "source P196.N76LiteralBridge.PeriodicAdapter",
    "source P196.N76WidthFourExclusion.WidthFourFrames",
    "source P196.P8UniversalPump.Data",
    "source P196.PaperMod11.Words",
    "source P196.RootedAllPhaseMod11.Core",
    "source P196.V3JunctionClosure.Phases",
    "source P196.V3JunctionClosure.Step",
    "77 parents and one recovered accepted Heads",
    "all official phases",
    "input status preserved",
    "six protected pins",
    "official verifier/support hashes",
    "fixed protected resources",
    "original report/log/wrapper hashes",
    "object P196.N228ReturningRootPairs.OpeningHeads",
    "object P196.N228WidthFiveSuffix.WidthFive",
    "two fresh official replays",
    "audit N228ReturningRootPairs.OpeningHeads.literal_four_head",
    "audit N228ReturningRootPairs.OpeningHeads.original_four_head",
    "audit N228ReturningRootPairs.OpeningHeads.first228_root_head",
    "audit N228WidthFiveSuffix.step_of_accept",
    "audit N228WidthFiveSuffix.execute_follows",
    "audit N228WidthFiveSuffix.all_candidates_rejected",
    "audit N228WidthFiveSuffix.first228_no_width_five_root",
    "seven inventories and axiom-free finite leaf",
    "transport accounting unchanged",
    "original_width5_final_manifest hash",
    "original_width5_final_intake hash",
    "original_width5_independent_source_peer hash",
    "original_width5_independent_repair_peer hash",
    "live official/tooling success and separate maintenance failure",
    "first failure member gap closed without accepting its target"
  ],
  "selected_source_count": 79,
  "accepted_base_parents": 77,
  "recovered_accepted_OpeningHeads": 1,
  "new_mathematical_modules": 1,
  "original_report_source_map_count": 6730,
  "source_claim_scope": "Selected79 only; complete report retained.",
  "objects": [
    {
      "module": "P196.N228ReturningRootPairs.OpeningHeads",
      "source_sha256": "8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0",
      "object_exists": true,
      "object_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "object_bytes": 251192,
      "member_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "member_bytes": 251192,
      "git_blob_sha1": "263c97733294df9d062e980c8dc65ec2f95d55cf",
      "exact": true
    },
    {
      "module": "P196.N228WidthFiveSuffix.WidthFive",
      "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
      "object_exists": true,
      "object_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "object_bytes": 353728,
      "member_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "member_bytes": 353728,
      "git_blob_sha1": "fc41dfae638c1a65c478705418a9e99ac5965653",
      "exact": true
    }
  ],
  "replay": {
    "accepted_module_keys": {
      "P196.N228ReturningRootPairs.OpeningHeads": "23ddd33679a9ddec2d94e393d25ebe64236a142612dccc4da5b13e313d360cdd",
      "P196.N228WidthFiveSuffix.WidthFive": "2a2cf113934bc19bf3f18a53bb9909ed636f09c9879ed877ff535f509bd82a77"
    },
    "accepted_unchanged_count": 0,
    "batch_size": 1,
    "errors": [],
    "incomplete_count": 0,
    "module_count": 2,
    "requested_replay_count": 2,
    "status": "passed"
  },
  "audits": [
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.literal_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.original_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.first228_root_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.step_of_accept",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.execute_follows",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.all_candidates_rejected",
      "axioms": [],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.first228_no_width_five_root",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    }
  ],
  "review_roles": {
    "independent_semantic_and_repair": "audit_prior",
    "repair_author_and_final_original_record_binder": "cap_search"
  },
  "source_review_locator_correction": {
    "old": "research/checkpoints/13b-original-width5-suffix3-recovery/reviews/audit_prior_semantic_pending.json",
    "actual": "research/checkpoints/13b-original-width5-suffix3/future/lean01/reviews/audit_prior_semantic_pending.json",
    "commit": "b756794943fb015db1550f44e344c36d4eb24719",
    "sha256": "ace8dfdfe7a9f2f5f04adb0e403f895b1b5b92cc88d17498e8fae11bcf2be3dd",
    "original_input_unchanged": true
  },
  "reader_corrections": [
    "MCP envelopes were unwrapped before parsing their raw JSON text.",
    "The inverse uses the complete recorded two-line replacement, including its line break; the shorter type-only trial was rejected.",
    "verification_support_sha256 is a keyed map; its lean_source.py value is bound."
  ],
  "original_bytes_changed": false,
  "first_failure_byte_gap_closed": true,
  "execution": {
    "compiler": 0,
    "replay": 0,
    "query": 0,
    "model": 0,
    "control": 0,
    "archive_transfer": 0,
    "archive_member_pass": 0
  },
  "P196_verdict": "UNRESOLVED"
}

```

### Original-record semantic binding

```json
{
  "schema": "p196-original-widthfive-final-semantic-binding-v1",
  "status": "PASS_INDEPENDENT_SOURCE_PEERS_PROMOTED_AGAINST_ACTUAL_OBJECTS_AND_REPLAYS",
  "scope": "Original N228Construction.First228 Q has no full physical word of length5 at any independent root Q(76*k.val), k:Fin3. Accepted head/third-last necessities reduce to the kernel-checked684 candidates over8 actual edges. No neutral free-cap width claim, seed196-entry certificate or global P196 conclusion is asserted.",
  "actual": {
    "run_id": 51747189692,
    "job_id": 159971491038,
    "head": "38786febbba87ad8f464306188d9316484410380",
    "strict_seconds": 80.37523590799998,
    "official": "SUCCESS",
    "tooling": "SUCCESS",
    "later_maintenance": "FAILURE: tools/audit_checkpoints.py absent",
    "job_sha256": "376c032a5a11d9140bf558ae8aaf2afec17ce25578682c5b7502b325be91d9ea"
  },
  "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
  "initial_independent_peer": {
    "commit": "b756794943fb015db1550f44e344c36d4eb24719",
    "path": "research/checkpoints/13b-original-width5-suffix3/future/lean01/reviews/audit_prior_semantic_pending.json",
    "sha256": "ace8dfdfe7a9f2f5f04adb0e403f895b1b5b92cc88d17498e8fae11bcf2be3dd"
  },
  "repair_independent_peer": {
    "commit": "57e4f34fb4c1b304e6ec8337f603d0299a7fc676",
    "sha256": "b45d653d0453cf4fc12dd4403295718b6baa2317fa3788e73f65c0ae23f82185"
  },
  "repair_delta_sha256": "1b2bce30bfef2eb6e604af0bd69622952362b81edc92ad2f878c3a5010b2d9e6",
  "source_inverse_exact": true,
  "all79_source_pins_exact": true,
  "all77_parent_pins_exact": true,
  "objects": [
    {
      "module": "P196.N228ReturningRootPairs.OpeningHeads",
      "source_sha256": "8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0",
      "object_exists": true,
      "object_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "object_bytes": 251192,
      "member_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "member_bytes": 251192,
      "git_blob_sha1": "263c97733294df9d062e980c8dc65ec2f95d55cf",
      "exact": true
    },
    {
      "module": "P196.N228WidthFiveSuffix.WidthFive",
      "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
      "object_exists": true,
      "object_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "object_bytes": 353728,
      "member_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "member_bytes": 353728,
      "git_blob_sha1": "fc41dfae638c1a65c478705418a9e99ac5965653",
      "exact": true
    }
  ],
  "replay": {
    "accepted_module_keys": {
      "P196.N228ReturningRootPairs.OpeningHeads": "23ddd33679a9ddec2d94e393d25ebe64236a142612dccc4da5b13e313d360cdd",
      "P196.N228WidthFiveSuffix.WidthFive": "2a2cf113934bc19bf3f18a53bb9909ed636f09c9879ed877ff535f509bd82a77"
    },
    "accepted_unchanged_count": 0,
    "batch_size": 1,
    "errors": [],
    "incomplete_count": 0,
    "module_count": 2,
    "requested_replay_count": 2,
    "status": "passed"
  },
  "audits": [
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.literal_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.original_four_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "N228OpeningHeads",
      "name": "N228ReturningRootPairs.OpeningHeads.first228_root_head",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.step_of_accept",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.execute_follows",
      "axioms": [
        "propext",
        "Quot.sound"
      ],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.all_candidates_rejected",
      "axioms": [],
      "log_visible": true
    },
    {
      "project": "OriginalWidthFiveSuffix",
      "name": "N228WidthFiveSuffix.first228_no_width_five_root",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "log_visible": true
    }
  ],
  "finite_certificate_axioms": [],
  "qualifiers": {
    "historical_input_status": "NEW_LEAN_KERNEL_NOT_RUN_ORIGINAL684_QUERY_ALREADY_COMPLETED_ONCE",
    "actual_input_status": "INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION",
    "report_registry_sha256": "904603857b7e705c0fa04df4ae6ab9f4480199cd404f743c0c666de3452c4889",
    "registry_scope": "Official aggregate; two exact fragment endpoint lists match the requested audits separately.",
    "source_peer_locator_correction": {
      "old": "research/checkpoints/13b-original-width5-suffix3-recovery/reviews/audit_prior_semantic_pending.json",
      "actual": "research/checkpoints/13b-original-width5-suffix3/future/lean01/reviews/audit_prior_semantic_pending.json",
      "commit": "b756794943fb015db1550f44e344c36d4eb24719",
      "sha256": "ace8dfdfe7a9f2f5f04adb0e403f895b1b5b92cc88d17498e8fae11bcf2be3dd",
      "original_input_unchanged": true
    },
    "reader_correction": "A data-only reader first expected the shorthand input status PASS; actual exact INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION is now matched. No original bytes, computation or compiler was repeated.",
    "review_roles": {
      "independent_semantic_and_repair": "audit_prior",
      "repair_author_and_final_original_record_binder": "cap_search"
    },
    "full_report_source_map_count": 6730,
    "selected_sources_claimed": 79
  },
  "execution": {
    "source_function": 0,
    "query": 0,
    "compiler": 0,
    "replay": 0,
    "model": 0,
    "control": 0,
    "archive_transfer": 0,
    "archive_member_pass": 0,
    "ref_update": 0
  },
  "P196_verdict": "UNRESOLVED"
}

```

### Original strict wrapper

```json
{
  "status": "PASS",
  "exit_code": 0,
  "seconds": 80.37523590799998,
  "command": [
    "/usr/bin/python3",
    "/home/runner/work/p196-algorithm/p196-algorithm/tools/verify.py",
    "--changed",
    "01cd5d7b3e8f81500cc3fdb48a33790ed451ee84",
    "--report-json",
    "/home/runner/work/_temp/13b-original-width5-suffix3/verification.json"
  ],
  "cpu_affinity": [
    0
  ],
  "virtual_memory_limit_bytes": 8589934592,
  "per_process_cpu_limit_seconds": 1200,
  "per_native_process_wall_limit_seconds": 1210,
  "whole_gate_wall_limit_seconds": 19500,
  "official_verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
  "official_report_sha256": "3b710b4859f6d464b3f7792b84dd8d4f99d94835e40564b0974121e90b74f8db",
  "log_sha256": "cb0f41491d8afc1899e207716550b617eeb8deb7f815d243d1e00b7f99387d60",
  "objects": {
    "P196.N228ReturningRootPairs.OpeningHeads": {
      "source_sha256": "8d3e1d0799ca8d4af78d52b20c1948ad8a6d91145e17e0d7122fef7c5ce52aa0",
      "object_exists": true,
      "object_sha256": "1057d45516003e4d7dbafc3784d7a5de0e1a20e5d2a5d00ef410a5cd65b1be83",
      "object_bytes": 251192
    },
    "P196.N228WidthFiveSuffix.WidthFive": {
      "source_sha256": "b5ceebcb54e96da0fd4de2b4bfd371a2d8ca1ae0d162e40adfc22b2fd5fc90ec",
      "object_exists": true,
      "object_sha256": "b807bdff693656b3aca133a0bf77072a7d076f91dfe80698fdae2ab21de7d39a",
      "object_bytes": 353728
    }
  },
  "native_attempt_status": "NEW_LEAN_KERNEL_NOT_RUN_ORIGINAL684_QUERY_ALREADY_COMPLETED_ONCE"
}

```

### Original official verification log

```text
[rules] reading registries and source files
[rules] hashed 1000 source files
[rules] hashed 2000 source files
[rules] hashed 3000 source files
[rules] hashed 4000 source files
[rules] hashed 5000 source files
[rules] hashed 6000 source files
[rules] scanned 1000/6730 source files
[rules] scanned 2000/6730 source files
[rules] scanned 3000/6730 source files
[rules] scanned 4000/6730 source files
[rules] scanned 5000/6730 source files
[rules] scanned 6000/6730 source files
[rules] 6730 Lean files, 554 projects, OK
[changed] against 01cd5d7b3e8f81500cc3fdb48a33790ed451ee84: 2 new/changed Lean file(s), 0 removed module(s); building 2 module(s); auditing 2 project(s)
[build] up to 1 Lean file(s) at a time
leLift/Target.lean:64:0: 'N228Construction.displacement_rate' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:65:0: 'N228Construction.three_lap_targets' does not depend on any axioms
info: ././././P196/N228CycleLift/Target.lean:66:0: 'N228Construction.first228_seams_bounded' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:67:0: 'N228Construction.all456_from_first228' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228CycleLift/Target.lean:68:0: 'N228Construction.first228_iff_target' depends on axioms: [propext, Quot.sound]
ℹ [75/80] Replayed P196.N76LiteralBridge.PeriodicAdapter
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:43:0: 'N76LiteralBridge.table_accept_iff_original_mod76' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:44:0: 'N76LiteralBridge.literal_first228_iff_original' depends on axioms: [propext, Quot.sound]
info: ././././P196/N76LiteralBridge/PeriodicAdapter.lean:45:0: 'N76LiteralBridge.literal_first228_all456' depends on axioms: [propext, Quot.sound]
ℹ [76/80] Replayed P196.N228ReturningRootPairs.OpeningHeads
info: ././././P196/N228ReturningRootPairs/OpeningHeads.lean:88:0: 'N228ReturningRootPairs.OpeningHeads.literal_four_head' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ReturningRootPairs/OpeningHeads.lean:89:0: 'N228ReturningRootPairs.OpeningHeads.original_four_head' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ReturningRootPairs/OpeningHeads.lean:90:0: 'N228ReturningRootPairs.OpeningHeads.first228_root_head' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [77/80] Replayed P196.N228ClosingPrefix.Core
info: ././././P196/N228ClosingPrefix/Core.lean:143:0: 'N228ClosingPrefix.phase75_exact_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingPrefix/Core.lean:144:0: 'N228ClosingPrefix.phase74_prefix64_next' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingPrefix/Core.lean:145:0: 'N228ClosingPrefix.literal_closing_head8_second' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [78/80] Replayed P196.N228ClosingTail.RootSuffix
info: ././././P196/N228ClosingTail/RootSuffix.lean:231:0: 'N228ClosingTail.literal_closing_first_three_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffix.lean:232:0: 'N228ClosingTail.first228_root_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffix.lean:233:0: 'N228ClosingTail.first228_prefix1714_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [79/80] Replayed P196.N228ClosingTail.RootSuffixThird
info: ././././P196/N228ClosingTail/RootSuffixThird.lean:375:0: 'N228ClosingTail.literal_closing_first_five_third_last' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././P196/N228ClosingTail/RootSuffixThird.lean:376:0: 'N228ClosingTail.first228_root_third_last' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [80/80] Built P196.N228WidthFiveSuffix.WidthFive
warning: ././././P196/N228WidthFiveSuffix/WidthFive.lean:89:24: `List.length_eq_zero` has been deprecated: use `List.length_eq_zero_iff` instead
info: ././././P196/N228WidthFiveSuffix/WidthFive.lean:138:0: 'N228WidthFiveSuffix.step_of_accept' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228WidthFiveSuffix/WidthFive.lean:139:0: 'N228WidthFiveSuffix.execute_follows' depends on axioms: [propext, Quot.sound]
info: ././././P196/N228WidthFiveSuffix/WidthFive.lean:140:0: 'N228WidthFiveSuffix.all_candidates_rejected' does not depend on any axioms
info: ././././P196/N228WidthFiveSuffix/WidthFive.lean:141:0: 'N228WidthFiveSuffix.first228_no_width_five_root' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
[build] OK
[kernel replay] 2 module(s); 0 unchanged since lean4checker last accepted them; 2 to re-check
[kernel replay] 2 chunk(s) of up to 1 modules, 1 at a time, budget 270 min
[kernel replay] 1/2 re-checked, 0.0 min
[kernel replay] 2/2 re-checked, 0.5 min
[kernel replay] 2 module(s) re-checked by lean4checker in 0.5 min
[axioms] 7 endpoints checked
ALL CHECKS PASSED (changed files only, against 01cd5d7b3e8f81500cc3fdb48a33790ed451ee84)

```
