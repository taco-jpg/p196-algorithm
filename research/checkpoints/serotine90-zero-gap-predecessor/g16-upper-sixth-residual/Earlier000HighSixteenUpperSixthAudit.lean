import P196.Direct196Nongrowth.Earlier000HighSixteenUpperSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000HighSixteenUpperSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (b s q u : Nat → Nat) (B S Q L : Nat)
    (hb : Admissible B b) (hs : Admissible S s)
    (hq : Admissible Q q) (hu : Admissible L u)
    (hB : 6 ≤ B) (hS : 6 ≤ S) (hQ : 6 ≤ Q) (hL : 6 ≤ L)
    (hbMode : carry b B = 1) (hsMode : carry s S = 0)
    (hqMode : carry q Q = 1) (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hBS : nextColumns b B 5 = s 5)
    (hSQ : nextColumns s S 5 = q 5)
    (hQU : nextColumns q Q 5 = u 5)
    (hb4 : b 4 = 16) (hs4 : s 4 = 6) (hq4 : q 4 = 14)
    (hb5 : b 5 = 17)
    (hLowU : carry u 5 = 1)
    (hLowV : carry (nextColumns u L) 5 = 0)
    (hLowR : carry (nextColumns (nextColumns u L) L) 5 = 1)
    (hBackR : carry (nextColumns (nextColumns u L) L) (L-5) = 0) :
    (s 5 = 15 ∧ q 5 = 10 + carry s (S-6) ∧
    u 5 = 6 + carry s (S-6) ∧ carry s (S-6) ≤ 1) ∧
    (let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((carry u (L-6)) ≤ 1 ∧ (carry v (L-6)) ≤ 1 ∧ (carry r (L-6)) ≤ 1 ∧ ((u 5) = 6 ∨ (u 5) = 7) ∧
  0 = ((r 5)+(carry r (L-6)))/10 ∧
  (v 5) = ((u 5)+1)%10 + ((u 5)+(carry u (L-6)))%10 ∧
  (r 5) = (v 5)%10 + ((v 5)+(carry v (L-6)))%10 ∧
  (g 5) = ((r 5)+1)%10 + ((r 5)+(carry r (L-6)))%10) ∧
    ((u 5) = 6 ∧
  (((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 13 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 14 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 15 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 16 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 17 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 18 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 9 ∧ (g 5) = 9 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0))) ∧
    carry u 6 = 0 ∧ carry v 6 = 1 ∧
    carry u (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry s (S-6) = 0 ∧ q 5 = 10 := by
  exact physical_sixteen_seventeen_upper_sixth b s q u B S Q L hb hs hq hu hB hS hQ hL
    hbMode hsMode hqMode hcU hcV hcR hBS hSQ hQU hb4 hs4 hq4 hb5 hLowU hLowV hLowR hBackR

#print axioms physical_sixteen_seventeen_upper_sixth
