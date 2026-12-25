# Accepted C4 zero/phase 和 history: two modules, three endpoints

Actual attempt `c4consumers_remaining2_20261225T041153Z` completed with outer exit0. Independent review `2d1f1e3a` passed850 checks with zero failures. All six original stages returned0 with recorded cleanup. This publication preserves their bytes 和 executes no proof.

All original canonical predecessor, width, carry, prefix, 和 first-palindrome hypotheses remain in the complete public declarations below. The history result returns the same `MiddleHistory` witness. These are conditional statements; no reachability, global branch exclusion, or original196 resolution follows.

Source credit stays57 for zero,125 for its phase appendix, 和 original70/current authenticated125 for history. Root85 supplied the private tactic repair only.

## P196Research57.BWideFourZero

Source `8b7b05be71bfe5c442d90a4f66dc5191b1329eee46b2622c6880ad5888246847`; object 293464 bytes / `b8203e3eb030079d4df16c106bab6b4f953e8d2aaec8dc8c073464d2290f107d`.

| Stage | Seconds | Exit |
|---|---:|---:|
| compile | 5.223868703000335 | 0 |
| official-replay | 2.773116486998333 | 0 |
| imported-audit | 2.0306804759966326 | 0 |

All selected endpoint axiom sets are exactly `propext`, `Classical.choice`, `Quot.sound`.

```lean
theorem actual_four_middle_zero
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hml : m+4 ≤ L) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hezero : carry (columnSum e L) L = 0)
    (heprefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      ∀ i, i < 4 → e (m+4+i) = 0
```

```lean
theorem actual_four_middle_zero_phase
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hml : m+4 ≤ L) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hezero : carry (columnSum e L) L = 0)
    (heprefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → e (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t
```

## P196Research70.BWideCFourHistory

Source `b6e2d5761513703722ed079a5e544c22166ee0eca1565e739fbd3883a4f257e3`; object 82512 bytes / `e66b9a81e9c2cbd23a2948fa5b2ff55d8dc10f961b9a23ee47ebb2575233fd35`.

| Stage | Seconds | Exit |
|---|---:|---:|
| compile | 1.8444587739977578 | 0 |
| official-replay | 1.0739053709985455 | 0 |
| imported-audit | 1.738302854999347 | 0 |

All selected endpoint axiom sets are exactly `propext`, `Classical.choice`, `Quot.sound`.

```lean
theorem actual196_cfour_zero_history
    (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (hL : L = 2*(m+4)+4) :
    ∃ h : MiddleHistory t m 4 d,
      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t
```

The capsule contains all73 sealed handoff files, including source/object/ilean/C files, full type audits, six logs/receipts, complete850-check review/auditor, controls, authorization, outer evidence, 和 original provenance. The original289-member attempt archive `38e0e42110427f41e981808b75895ef5765fc8cb1193f04e2bb5c6da6f149d38` is referenced without recapture. No89 old objects/runtime binaries are duplicated. New canonical keys 和 traces remain null. Original decimal196 remains unresolved.
