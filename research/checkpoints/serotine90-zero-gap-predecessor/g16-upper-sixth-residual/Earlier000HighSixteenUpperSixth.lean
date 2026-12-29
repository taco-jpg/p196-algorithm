import P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
import P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual

/-! SOURCE_ONLY_UNCOMPILED.
Requires selected prefix-factoring source0aea4897, not the old accepted object.
The complete shared prefix and same upper sixth-profile result are retained. -/
namespace P196.Direct196Nongrowth.Earlier000HighSixteenUpperSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction
open P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem physical_sixteen_seventeen_upper_sixth
    (b s q u : Nat → Nat) (B S Q L : Nat)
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
    HighSixteenSixthEquations (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    HighSixteenSixthProfiles (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    carry u 6 = 0 ∧ carry v 6 = 1 ∧
    carry u (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry s (S-6) = 0 ∧ q 5 = 10 := by
  have hPrefix := physical_sixteen_seventeen_upper_prefix b s q u B S Q hb hs hq hB hS hQ
    hbMode hsMode hqMode hBS hSQ hQU hb4 hs4 hq4 hb5
  have huExact := hPrefix.2.2.1
  have hsBit := hPrefix.2.2.2
  have huRange : u 5 = 6 ∨ u 5 = 7 := by omega
  have hPhysical := physical_high_sixteen_sixth_residual
    u L hu hL hcU hcV hcR hLowU hLowV hLowR hBackR huRange
  have huSix : u 5 = 6 := hPhysical.2.1.1
  have hsZero : carry s (S-6) = 0 := by omega
  have hqTen : q 5 = 10 := by
    have hqExact := hPrefix.2.1
    omega
  exact ⟨hPrefix,hPhysical,hsZero,hqTen⟩

#print axioms physical_sixteen_seventeen_upper_sixth
end P196.Direct196Nongrowth.Earlier000HighSixteenUpperSixth
