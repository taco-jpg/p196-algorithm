import P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
set_option autoImplicit false
set_option Elab.async false
example
    (b s q u v : Nat → Nat) (B S Q U V : Nat)
    (hb : Admissible B b) (hs : Admissible S s)
    (hq : Admissible Q q) (hu : Admissible U u) (hv : Admissible V v)
    (hB : 6 ≤ B) (hS : 6 ≤ S) (hQ : 6 ≤ Q) (hU : 6 ≤ U) (hV : 6 ≤ V)
    (hbMode : carry b B = 1) (hsMode : carry s S = 0)
    (hqMode : carry q Q = 1) (huMode : carry u U = 0)
    (hBS : nextColumns b B 5 = s 5)
    (hSQ : nextColumns s S 5 = q 5)
    (hQU : nextColumns q Q 5 = u 5)
    (hUV : nextColumns u U 5 = v 5)
    (hb4 : b 4 = 16) (hs4 : s 4 = 6) (hq4 : q 4 = 14)
    (hb5 : b 5 = 17) (huLow5 : carry u 5 = 1)
    (hvBack5 : carry v (V-5) = 0) : False :=
  physical_sixteen_seventeen_upper_impossible b s q u v B S Q U V hb hs hq hu hv hB hS hQ hU hV
    hbMode hsMode hqMode huMode hBS hSQ hQU hUV hb4 hs4 hq4 hb5 huLow5 hvBack5
#print axioms physical_sixteen_seventeen_upper_impossible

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
