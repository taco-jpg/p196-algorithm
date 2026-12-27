import P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier

#check @P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve
#print P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve
#print axioms P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve

example
    (x w v s m : Nat → Nat)
    (P Q : Nat)
    (hx : Admissible P x)
    (hw : Admissible Q w)
    (hv : Admissible Q v)
    (hs : Admissible Q s)
    (hroom : 7 < P)
    (hwidth : Q = P + 1)
    (hxg : carry x P = 1)
    (hwng : carry w Q = 0)
    (hvng : carry v Q = 0)
    (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm : ∀ i, i < Q → nextColumns s Q i = m i)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,14])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,8])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,17])
    (hm5 : m 5 = 15)
    (hxlast : x 4 = 4 ∧ x 5 = 9)
    (k j c b f a e : Nat → Nat)
    (hm : Admissible Q m)
    (hk : Admissible (Q+1) k)
    (hj : Admissible (Q+1) j)
    (hc : Admissible (Q+1) c)
    (hb : Admissible (Q+1) b)
    (hf : Admissible (Q+1) f)
    (ha : Admissible (Q+2) a)
    (he : Admissible (Q+3) e)
    (hMGrow : carry m Q=1)
    (hKZero : carry k (Q+1)=0)
    (hJZero : carry j (Q+1)=0)
    (hCZero : carry c (Q+1)=0)
    (hBZero : carry b (Q+1)=0)
    (hFGrow : carry f (Q+1)=1)
    (hAGrow : carry a (Q+2)=1)
    (hMK : ∀ i, i < Q+1 → nextColumns m Q i=k i)
    (hKJ : ∀ i, i < Q+1 → nextColumns k (Q+1) i=j i)
    (hJC : ∀ i, i < Q+1 → nextColumns j (Q+1) i=c i)
    (hCB : ∀ i, i < Q+1 → nextColumns c (Q+1) i=b i)
    (hBF : ∀ i, i < Q+1 → nextColumns b (Q+1) i=f i)
    (hFA : ∀ i, i < Q+2 → nextColumns f (Q+1) i=a i)
    (hAE : ∀ i, i < Q+3 → nextColumns a (Q+2) i=e i)
    (hKLow6 : carry k 6=1)
    (hJLow6 : carry j 6=0)
    (hCLow6 : carry c 6=1)
    (hBLow6 : carry b 6=0)
    (hKBack6 : backCarry k (Q+1) 6=0)
    (hJBack6 : backCarry j (Q+1) 6=1)
    (hCBack6 : backCarry c (Q+1) 6=0)
    (hBBack6 : backCarry b (Q+1) 6=1)
    (hF5 : f 5=6)
    (hA5 : a 5=14)
    (hEBack6 : backCarry e (Q+3) 6=1) :
    (((x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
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
  backCarry s Q (((8+2*k)+1)+1) = 1)))) ∧
    (m 6 = 3 ∨ m 6 = 12) := by
  exact P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve
    x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng hxw hwv hvs hsm hwp hvp hsp hm5 hxlast k j c b f a e hm hk hj hc hb hf ha he hMGrow hKZero hJZero hCZero hBZero hFGrow hAGrow hMK hKJ hJC hCB hBF hFA hAE hKLow6 hJLow6 hCLow6 hBLow6 hKBack6 hJBack6 hCBack6 hBBack6 hF5 hA5 hEBack6
