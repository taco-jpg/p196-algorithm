import P196.Direct196Nongrowth.Earlier100ThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier100ThirdColumn

set_option autoImplicit false
set_option Elab.async false

#check (physical100_eleven_third_restrictions :
  ∀ (u : Nat → Nat) (L : Nat),
    Admissible L u → 3 ≤ L → u 0 = 11 → u 1 = 7 →
    carry u L = 1 →
    carry (nextColumns u L) (L + 1) = 0 →
    carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0 →
    nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 11 →
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    let g := nextColumns r (L + 1)
    v 1 = 9 ∧ r 1 = 9 ∧ g 1 = 9 ∧ carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ g 2 ≤ 11 ∧ SourceThirdCases (u 2))

#print axioms physical100_eleven_third_restrictions
