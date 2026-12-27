import P196.Direct196Nongrowth.ResidualThirdColumnSeven

set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory DecimalZeroGap

example
    (x w v s m : Nat → Nat) (P Q : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hroom : 7 < P) (hwidth : Q = P + 1)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm : ∀ i, i < Q → nextColumns s Q i = m i)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,14])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,8])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,17])
    (hm5 : m 5 = 15) (hxlast : x 4 = 4 ∧ x 5 = 9) :
    (x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
    (w 6 = 1 ∨ w 6 = 2 ∨ w 6 = 3 ∨ w 6 = 4 ∨ w 6 = 9) ∧
    m 6 ≠ 9 ∧
    (m 6 = 0 →
      x 6 = 11 ∧ w 6 = 1 ∧ v 6 = 4 ∧ s 6 = 9 ∧
      w 7 = 9 ∧ v 7 = 9 ∧ s 7 = 9 ∧ m 7 = 0 ∧
      x 7 = 7 + 9 * backCarry x P 7 ∧
      carry x 8 = backCarry x P 7 ∧
      carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1) ∧
    (x 6 = 14 →
      m 6 = 18 ∧ x 7 = 9 ∧ w 7 = 4 ∧
      backCarry x P 7 = 0 ∧ backCarry x P 8 = 0 ∧
      carry x 8 = 1 ∧ carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      v 7 = 8 + backCarry w Q 8 ∧
      s 7 = 16 + 2 * backCarry w Q 8 + backCarry v Q 8 ∧
      m 7 = 13 + 4 * backCarry w Q 8 + 2 * backCarry v Q 8 + backCarry s Q 8 ∧
      backCarry w Q 8 + backCarry v Q 8 ≤ 1 ∧ 13 ≤ m 7 ∧ m 7 ≤ 18) := by
  exact P196.Direct196Nongrowth.ResidualThirdColumnSeven.residual_third_column_seven
    x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng
    hxw hwv hvs hsm hwp hvp hsp hm5 hxlast

#print axioms P196.Direct196Nongrowth.ResidualThirdColumnSeven.residual_third_column_seven
