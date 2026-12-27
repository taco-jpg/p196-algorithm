import P196.Actual196BSecondNongrowingRootOneLowNonzeroFifthTransport
import P196.Actual196BSecondNongrowingRootOneLowSixteenElevenObstruction

/-!
The saved four-step low nonzero-fifth transport lands in the bounded
sixteen-eleven branch. This direct composition excludes its initial
two fifth-column choices after the stated actual time threshold.
All witnesses come from the retained actual transport.
Independent source review and strict Lean compilation remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNonzeroFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneLowNonzeroFifthTransport
open Actual196BSecondNongrowingRootOneLowSixteenElevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The whole displayed fifth-column branch is impossible after fifteen actual steps. -/
theorem actual_eleven_eight_eighteen_two_fifth_impossible
    (c t L : Nat) (d : Nat → Nat)
    (hc : c ≤ 1) (ht : 15 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [11,8,18,2,7+9*c]) : False := by
  obtain ⟨e,K,_he,hK,_hw1,_hm1,_hc1,_hp1,hrest1⟩ :=
    actual_eleven_eight_eighteen_two_fifth_transport
      c t L d hc (by omega) hL hd hp
  obtain ⟨g,H,_hg,hH,_hw2,_hm2,_hc2,b,z,hb,_hz,_hp2,_hport2,hrest2⟩ := hrest1
  obtain ⟨h,N,_hh,hN,_hw3,_hm3,_hc3,_hp3,hrest3⟩ := hrest2
  obtain ⟨j,J,hj,hJ,_hw4,_hm4,_hc4,r,w,hr,_hw,_hp4,_hport4,_hboundary⟩ := hrest3
  exact actual_sixteen_eleven_eleven_eight_bounded_impossible
    (t-4) J (2+2*c+5*b+9*r) j
    (by omega) (by omega) (by omega) (by omega) hj _hp4

#print axioms actual_eleven_eight_eighteen_two_fifth_impossible

end Actual196BSecondNongrowingRootOneLowNonzeroFifthObstruction
