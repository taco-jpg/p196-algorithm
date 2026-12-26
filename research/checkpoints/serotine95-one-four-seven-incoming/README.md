# Actual OneFourSeven incoming profile

AUTHOR_SOURCE_PASS_NATIVE_PENDING. P196 remains UNDECIDED.

Source pair: 0c0edf5c8a17fac43ed7c55e840409933d952f22.

```lean
theorem actual196_one_four_seven_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W)
    (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 1)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 7) :
    6 ≤ W ∧
    ∃ r : Nat → Nat, ∃ L b c h : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 5 ≤ L ∧
      carry (columnSum r L) L = 1 ∧ L+1 = W ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [(columnSum r L) 0, (columnSum r L) 1, (columnSum r L) 2] =
        [10, 3+9*b, 4+9*c] ∧
      [carry (columnSum r L) 0, carry (columnSum r L) 1,
        carry (columnSum r L) 2, carry (columnSum r L) 3] = [0, 1, b, c] ∧
      [carry (columnSum r L) L, carry (columnSum r L) (L-1),
        carry (columnSum r L) (L-2), carry (columnSum r L) (L-3)] = [1, b, c, h] ∧
      (L = 5 → c = 0 ∧ h = b) ∧ (L = 6 → h = c)
```

The draft excludes current width four by reflection and width five by odd central sum. Accepted helpers select the SAME growing predecessor. Two new scalar equations determine its affine head; parity and coincident carry indices establish the width-five/six overlaps. No occurrence, generic prefix exclusion, First228 witness, or original196 Entry is asserted.

Eight literal accepted OneSevenSix helpers are reused. The 36 author checks are static/API/provenance checks. Two new scalar cells were diagnosed once: 228 assignments, 12 antecedents, zero counterexamples. No accepted proof, native stage, or original endpoint was rerun.

The raw public type excluding the leading space of the delimiter ` := by` is1017 bytes; including that delimiter space gives1018. Both retain the initial newline and trim to1012. The complete imported audit applies all nine callers.

Independent source review and Lean4.19 compilation remain pending. All candidate .lean.txt files stay outside the verified tree. This source does not enlarge the current fixed THREE retry.
