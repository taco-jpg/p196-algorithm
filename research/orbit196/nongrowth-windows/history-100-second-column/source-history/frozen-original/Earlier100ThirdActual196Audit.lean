import P196.Direct196Nongrowth.Earlier100ThirdActual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100ThirdColumn
open P196.Direct196Nongrowth.Earlier100ThirdActual196

set_option autoImplicit false
set_option Elab.async false

#check (actual196100_eleven_third_restrictions :
  ∀ (T L W : Nat) (p g : Nat → Nat),
    8 ≤ T →
    Canonical (orbit 196 (T - 6)) p L →
    Canonical (orbit 196 (T - 3)) g W →
    3 ≤ L → columnSum p L 0 = 11 →
    carry (columnSum p L) L = 1 →
    carry (nextColumns (columnSum p L) L) (L + 1) = 0 →
    carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0 →
    columnSum g W 0 = 11 →
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    u 1 = 7 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) ∧
    v 1 = 9 ∧ r 1 = 9 ∧ columnSum g W 1 = 9 ∧ carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (columnSum g W 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ columnSum g W 2 ≤ 11 ∧
    SourceThirdCases (u 2))

#print axioms actual196100_eleven_third_restrictions
