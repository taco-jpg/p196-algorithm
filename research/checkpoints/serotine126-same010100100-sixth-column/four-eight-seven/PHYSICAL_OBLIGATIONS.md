# Physical adapter obligation

Source status: pending. Raw source is complete and uncompiled; this document is not an accepted physical theorem.

Keep the original eight premise block, with no alpha rename needed because terminal is used:

```lean
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
```

Add only:
```lean
    (hpair : (s 3 = 4 ∧ s 4 = 7) ∨ (s 3 = 8 ∧ s 4 = 17))
    (hq3 : (iterPairs s L 6).2 3 = 9) :
    (iterPairs s L 6).2 4 ≠ 9
```

Reuse the existing FourEight fourth trace and accepted SixRecurrenceSupport, FifthPhysical width>=6, alignment, and physical emission adapters. All Y/Z/C/E values in the raw54-argument call must be aliases of the same Rk/Wk trajectory. Derive Y1=14+C0 and the a-shifted growth from the correlated pair; do not add them as public assumptions.

Inside hypothetical Y6=9, apply the new raw prefix-profile theorem to derive Z6=C6=0. Derive actual growth1199→2199 using B6=0; derive Z7=10,C7=1,Y7=9 and actual B7=1. Only then apply nongrowth_2199 to obtain4399 and the row8 low carry. Supply actual index5 emissions at rows6/7 and actual C8 quotient, yielding Z8<=1,C8=0,Y9=18. Contradict the original terminal bound.

The nongrowth_2199 signature has the essential premise carry q (L-4)=1. It is not a head-only implication. No width7, chosen boundary carry, initial-sixth, extra future-prefix, or terminal-only hypothesis is permitted.
