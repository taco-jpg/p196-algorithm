import P196.Actual196FourteenSourceNineReturnSlice01

/-! Source-only checkpoint for the distinct older-F lane.
Reuse the accepted generic inverse and nine-zero port supplier.
No native compile/replay/audit has been performed for this module. -/
namespace P196.Direct196Nongrowth.Earlier000OlderSixNineRaw

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem third_arithmetic (epsilon : Nat) (he : epsilon ≤ 1) :
    1 ≤ 3 + 4 * epsilon ∧ 3 + 4 * epsilon ≤ 17 ∧
    3 + 4 * epsilon ≠ 9 ∧
    10 + (3 + 4 * epsilon) / 2 = 11 + 2 * epsilon := by
  omega

theorem six_nine_odd_third_nongrowing_source
    (epsilon : Nat) (he : epsilon ≤ 1) (s : List Nat)
    (h : NoOverflow [6,9,3+4*epsilon] s 0 0) :
    s = [3,4,11+2*epsilon] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hthird := third_arithmetic epsilon he
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique
    (3+4*epsilon) a2 0 1 z2 hthird.1 hthird.2.1 hthird.2.2.1
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 + 2 * epsilon := by
    calc
      a2 = 10 + (3 + 4 * epsilon) / 2 := by
        simpa only [Nat.mul_one,Nat.sub_zero] using heq2
      _ = 11 + 2 * epsilon := hthird.2.2.2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

#print axioms six_nine_odd_third_nongrowing_source
end P196.Direct196Nongrowth.Earlier000OlderSixNineRaw
