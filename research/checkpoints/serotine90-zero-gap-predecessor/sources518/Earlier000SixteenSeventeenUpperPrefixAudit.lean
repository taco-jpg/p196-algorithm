import P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperPrefix
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
set_option autoImplicit false
set_option Elab.async false
example (b s q u : Nat → Nat) (B S Q : Nat)
    (hb : Admissible B b) (hs : Admissible S s) (hq : Admissible Q q)
    (hB : 6 ≤ B) (hS : 6 ≤ S) (hQ : 6 ≤ Q)
    (hbMode : carry b B = 1) (hsMode : carry s S = 0)
    (hqMode : carry q Q = 1)
    (hBS : nextColumns b B 5 = s 5)
    (hSQ : nextColumns s S 5 = q 5)
    (hQU : nextColumns q Q 5 = u 5)
    (hb4 : b 4 = 16) (hs4 : s 4 = 6) (hq4 : q 4 = 14)
    (hb5 : b 5 = 17) :
    s 5 = 15 ∧ q 5 = 10 + carry s (S-6) ∧
    u 5 = 6 + carry s (S-6) ∧ carry s (S-6) ≤ 1 := by
  exact physical_sixteen_seventeen_upper_prefix b s q u B S Q hb hs hq hB hS hQ
    hbMode hsMode hqMode hBS hSQ hQU hb4 hs4 hq4 hb5

#print axioms physical_sixteen_seventeen_upper_prefix
