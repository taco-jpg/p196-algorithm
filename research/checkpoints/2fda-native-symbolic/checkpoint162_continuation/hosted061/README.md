# CP162 hosted061

Decimal196 和 global first-hit k1 remain OPEN.

Three targets passed strict Lean4.19 compilation, official SAME-object replay, 和 complete imported type/axiom audits. Only propext, Classical.choice, 和 Quot.sound occur. The ledger contains222 checked pairs 和946 artifact exports; these counts are not a percentage of P196 solved.

## P196.Actual196SixteenElevenEightThreeObstruction

```text
Actual196SixteenElevenEightThreeObstruction.actual_sixteen_eleven_eight_three_small_fifth_impossible : ∀ (t L k : Nat)
  (digits : Nat → Nat),
  5 ≤ L →
    k < 2 →
      DecimalDigits.Canonical (Lychrel196.orbit 196 t) digits L →
        SevenColumnProjection.wordPrefix (DecimalDigits.columnSum digits L) 5 = [16, 11, 8, 3, 2 + 9 * k] → False
'Actual196SixteenElevenEightThreeObstruction.actual_sixteen_eleven_eight_three_small_fifth_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Source: `41498168db449be5dec98c3b60f04c507d370737`; checked object: `43e04ee58d25124de37527ee92e3377ca4f654e7`; original result: `4b460a6ef32f6f4448284ef4aaae9a6cd30d7ae4`.

## P196.Actual196FifteenNineOneSmallFifthObstruction

```text
Actual196TwoFourteenOuterOneZero.actual_fifteen_nine_one_three_three_impossible : ∀ (t L : Nat) (digits : Nat → Nat),
  5 ≤ L →
    DecimalDigits.Canonical (Lychrel196.orbit 196 t) digits L →
      SevenColumnProjection.wordPrefix (DecimalDigits.columnSum digits L) 5 = [15, 9, 1, 3, 3] → False
'Actual196TwoFourteenOuterOneZero.actual_fifteen_nine_one_three_three_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Source: `53be528084423efe8765eede2f200c98bf6ef2cd`; checked object: `0015faeda1f7a3bc5f28a419e4db4ebd23028767`; original result: `21351c9e5dba0bdf21d0afdc7f2d43f129dee323`.

## P196.Actual196OneNineSeventeenZeroFifthRestriction

```text
Actual196TwoFourteenOuterOneZero.actual_one_nine_seventeen_zero_fifth_fourth : ∀ (t L w : Nat) (digits : Nat → Nat),
  5 ≤ L →
    DecimalDigits.Canonical (Lychrel196.orbit 196 t) digits L →
      SevenColumnProjection.wordPrefix (DecimalDigits.columnSum digits L) 5 = [1, 9, 17, w, 0] → w = 9 ∨ w = 10
'Actual196TwoFourteenOuterOneZero.actual_one_nine_seventeen_zero_fifth_fourth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Source: `b61735db66f951101737d93f20eda6e98afc907c`; checked object: `0b072e894a45a89bbb540ec468fa3498e54c3d47`; original result: `f8cec4aa35bac51fb1905b185efc63c22ad1fdf7`.

## Preserved failures 和 continuation

C2 source30ede failed on the missing LowNineRefinement import; repair6045 adds that accepted import. Final-P ec22 failed on an unused private binder; repair99eb changes hd to _hd. Complete original logs/results are retained. Unchanged C2 descendants remain uncompiled. Hosted062 preparation continues with15 fresh sources.

All4 hosted jobs saved native 和 export artifacts. Publication hit HTTP403 quota0; exact literal packets were recovered from saved output 和 published unchanged through the repository connector. No proof or object encoding was repeated.

Partial local060 is excluded: strict/replay passed, imported audit remains unsealed. Its exact object is saved in Librarylibfile_f5cdfc28c40c8191b8438c0692221be1. The shared executor remains offline. No new branch or automation was created.
