import P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier
set_option autoImplicit false
set_option maxRecDepth 100000

#check @P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier
#print P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier
#print axioms P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier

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
    ((x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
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
      backCarry w Q 8 + backCarry v Q 8 ≤ 1 ∧ 13 ≤ m 7 ∧ m 7 ≤ 18)) ∧
    (m 6 = 0 → m 8 ≤ 4 ∧
      ∃ n : Nat, 8+2*n < P ∧ ((w (8+2*n) = 14 ∧ v (8+2*n) = 9 ∧ s (8+2*n) = 9 ∧ m (8+2*n) = 0 ∧
    x (8+2*n) = 7 + 9 * backCarry x P (8+2*n) ∧
    carry x ((8+2*n)+1) = backCarry x P (8+2*n) ∧
    carry w ((8+2*n)+1) = 1 ∧ carry v ((8+2*n)+1) = 0 ∧ carry s ((8+2*n)+1) = 1 ∧
    backCarry w Q ((8+2*n)+1) = 1 ∧ backCarry v Q ((8+2*n)+1) = 1 ∧
    backCarry s Q ((8+2*n)+1) = 1) ∨
  (w (8+2*n) = 17 ∧ x (8+2*n) = 9 ∧ backCarry x P ((8+2*n)-1) = 0 ∧
    backCarry x P (8+2*n) = 1 ∧ backCarry x P ((8+2*n)+1) = 1 ∧ carry x ((8+2*n)+1) = 0 ∧
    carry w ((8+2*n)+1) = 1 ∧ carry v ((8+2*n)+1) = 1 ∧ carry s ((8+2*n)+1) = 1 ∧
    ((v (8+2*n) = 14 ∧ s (8+2*n) = 9 ∧ m (8+2*n) = 0 ∧ backCarry w Q ((8+2*n)+1) = 0 ∧
       backCarry v Q ((8+2*n)+1) = 1 ∧ backCarry s Q ((8+2*n)+1) = 1) ∨
     (v (8+2*n) = 15 ∧ s (8+2*n) = 10 + backCarry v Q ((8+2*n)+1) ∧
       m (8+2*n) = 1 + 2 * backCarry v Q ((8+2*n)+1) + backCarry s Q ((8+2*n)+1) ∧
       backCarry w Q ((8+2*n)+1) = 1 ∧ 1 ≤ m (8+2*n) ∧ m (8+2*n) ≤ 4)))) ∧
        ∀ k : Nat, k < n → ((w (8+2*k) = 9 ∧ v (8+2*k) = 9 ∧ s (8+2*k) = 9 ∧ m (8+2*k) = 0 ∧
  x (8+2*k) = 2 + 9 * backCarry x P (8+2*k) ∧
  carry x ((8+2*k)+1) = backCarry x P (8+2*k) ∧
  carry w ((8+2*k)+1) = 0 ∧ carry v ((8+2*k)+1) = 0 ∧ carry s ((8+2*k)+1) = 1 ∧
  backCarry w Q ((8+2*k)+1) = 1 ∧ backCarry v Q ((8+2*k)+1) = 1 ∧
  backCarry s Q ((8+2*k)+1) = 1) ∧
(w ((8+2*k)+1) = 9 ∧ v ((8+2*k)+1) = 9 ∧ s ((8+2*k)+1) = 9 ∧ m ((8+2*k)+1) = 0 ∧
  x ((8+2*k)+1) = 7 + 9 * backCarry x P ((8+2*k)+1) ∧
  carry x (((8+2*k)+1)+1) = backCarry x P ((8+2*k)+1) ∧
  carry w (((8+2*k)+1)+1) = 0 ∧ carry v (((8+2*k)+1)+1) = 0 ∧ carry s (((8+2*k)+1)+1) = 1 ∧
  backCarry w Q (((8+2*k)+1)+1) = 1 ∧ backCarry v Q (((8+2*k)+1)+1) = 1 ∧
  backCarry s Q (((8+2*k)+1)+1) = 1))) :=
  P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng hxw hwv hvs hsm hwp hvp hsp hm5 hxlast

#check @P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_six_seven_nine_frontier
#print P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_six_seven_nine_frontier
#print axioms P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_six_seven_nine_frontier

example
    (x w v s m : Nat → Nat) (P Q i a : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hBefore : i-1 < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (hW0 : w 0 = 1) (ha : a = 6 ∨ a = 7)
    (hFrame : x (i-1) = a + 9 * backCarry x P (i-1) ∧
  carry x i = backCarry x P (i-1) ∧
  carry w i = 0 ∧ carry v i = 0 ∧ carry s i = 1 ∧
  backCarry w Q i = 1 ∧ backCarry v Q i = 1 ∧ backCarry s Q i = 1) :
    m i ≤ 4 ∧ ∃ n : Nat, i+2*n < P ∧ ((w (i+2*n) = 14 ∧ v (i+2*n) = 9 ∧ s (i+2*n) = 9 ∧ m (i+2*n) = 0 ∧
    x (i+2*n) = 14-a + 9 * backCarry x P (i+2*n) ∧
    carry x ((i+2*n)+1) = backCarry x P (i+2*n) ∧
    carry w ((i+2*n)+1) = 1 ∧ carry v ((i+2*n)+1) = 0 ∧ carry s ((i+2*n)+1) = 1 ∧
    backCarry w Q ((i+2*n)+1) = 1 ∧ backCarry v Q ((i+2*n)+1) = 1 ∧
    backCarry s Q ((i+2*n)+1) = 1) ∨
  (a = 7 ∧ (w (i+2*n) = 17 ∧ x (i+2*n) = 9 ∧ backCarry x P ((i+2*n)-1) = 0 ∧
    backCarry x P (i+2*n) = 1 ∧ backCarry x P ((i+2*n)+1) = 1 ∧ carry x ((i+2*n)+1) = 0 ∧
    carry w ((i+2*n)+1) = 1 ∧ carry v ((i+2*n)+1) = 1 ∧ carry s ((i+2*n)+1) = 1 ∧
    ((v (i+2*n) = 14 ∧ s (i+2*n) = 9 ∧ m (i+2*n) = 0 ∧ backCarry w Q ((i+2*n)+1) = 0 ∧
       backCarry v Q ((i+2*n)+1) = 1 ∧ backCarry s Q ((i+2*n)+1) = 1) ∨
     (v (i+2*n) = 15 ∧ s (i+2*n) = 10 + backCarry v Q ((i+2*n)+1) ∧
       m (i+2*n) = 1 + 2 * backCarry v Q ((i+2*n)+1) + backCarry s Q ((i+2*n)+1) ∧
       backCarry w Q ((i+2*n)+1) = 1 ∧ 1 ≤ m (i+2*n) ∧ m (i+2*n) ≤ 4))))) ∧
      ∀ k : Nat, k < n → ((w (i+2*k) = 9 ∧ v (i+2*k) = 9 ∧ s (i+2*k) = 9 ∧ m (i+2*k) = 0 ∧
  x (i+2*k) = (9-a) + 9 * backCarry x P (i+2*k) ∧
  carry x ((i+2*k)+1) = backCarry x P (i+2*k) ∧
  carry w ((i+2*k)+1) = 0 ∧ carry v ((i+2*k)+1) = 0 ∧ carry s ((i+2*k)+1) = 1 ∧
  backCarry w Q ((i+2*k)+1) = 1 ∧ backCarry v Q ((i+2*k)+1) = 1 ∧
  backCarry s Q ((i+2*k)+1) = 1) ∧
(w ((i+2*k)+1) = 9 ∧ v ((i+2*k)+1) = 9 ∧ s ((i+2*k)+1) = 9 ∧ m ((i+2*k)+1) = 0 ∧
  x ((i+2*k)+1) = a + 9 * backCarry x P ((i+2*k)+1) ∧
  carry x (((i+2*k)+1)+1) = backCarry x P ((i+2*k)+1) ∧
  carry w (((i+2*k)+1)+1) = 0 ∧ carry v (((i+2*k)+1)+1) = 0 ∧ carry s (((i+2*k)+1)+1) = 1 ∧
  backCarry w Q (((i+2*k)+1)+1) = 1 ∧ backCarry v Q (((i+2*k)+1)+1) = 1 ∧
  backCarry s Q (((i+2*k)+1)+1) = 1)) :=
  P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier.residual_third_six_seven_nine_frontier x w v s m P Q i a hx hw hv hs hwidth hi0 hBefore hxg hwng hvng hsng hxw hwv hvs hsm hW0 ha hFrame
