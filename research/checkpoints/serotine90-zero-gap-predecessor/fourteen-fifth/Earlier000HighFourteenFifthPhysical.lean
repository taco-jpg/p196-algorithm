import P196.Direct196Nongrowth.Earlier000NineFourthPhysical
import P196.Direct196Nongrowth.Earlier000HighFourthPorts
import P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The full supplied fourth profile and exact selected ports are retained.
Only the same U,V,R common-width rows enter the fifth-column balance.
No terminal fifth-coordinate bound, additional bit, or fresh row is assumed. -/
namespace P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem selected_fourteen (a b c x y z : Nat)
    (h : HighFourthPorts a b c 14 x y z) :
    a = 14 ∧ b = 8 ∧ c = 17 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases h with h13 | h14 | h15 | h16
  · have hBad := h13.2.2.2.1
    omega
  · exact ⟨h14.1, h14.2.1, h14.2.2.1, h14.2.2.2.2⟩
  · have hBad := h15.2.2.2.1
    omega
  · have hBad := h16.2.2.2.1
    omega

private theorem fifth_sub (L : Nat) : L - 1 - 4 = L - 5 := by omega

private theorem low_third_ports (u : Nat → Nat) (L : Nat)
    (h : FourthNineResult u L 14) :
    carry u 3 = 0 ∧ carry (nextColumns u L) 3 = 1 := by
  rcases h with ⟨_, _, _, _, _, hU, hV, _, _, _, _, _⟩
  exact ⟨hU, hV⟩

theorem physical_high_fourteen_fifth_small
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hFull : FourthNineResult u L 14)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 14
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4))) :
    FourthNineResult u L 14 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 14
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    u 4 ≤ 1 ∧ nextColumns u L 4 ≤ 4 := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  obtain ⟨hU3, hV3, _, hBackU4, hBackV4, hBackR4⟩ :=
    selected_fourteen (u 3) (v 3) (r 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts
  have hLow := low_third_ports u L hFull
  have hLowU4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    rw [hU3, hLow.1]
  have hLowV4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hV3, hLow.2]
  have h4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 5) hL
  have hFoldU := folded_carry_transition u L 4 h4 hu.2.2.2.1
  have hFoldV := folded_carry_transition v L 4 h4 hv.2.2.2.1
  have hFoldR := folded_carry_transition r L 4 h4 hr.2.2.2.1
  have hA : 0 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [hBackU4, fifth_sub] using hFoldU.2
  have hB : 0 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [hBackV4, fifth_sub] using hFoldV.2
  have hC : 0 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [hBackR4, fifth_sub] using hFoldR.2
  have hUV : v 4 + 10 * ((u 4 + 1) / 10) =
      2 * u 4 + 1 + carry u (L - 5) := by
    have h := next_column_no_overflow u L 4 h4 hu.2.2.2.1 hcU
    rw [hFoldU.1, hLowU4, hBackU4] at h
    simpa only [Nat.add_zero, fifth_sub] using h
  have hVR : r 4 + 10 * (v 4 / 10) =
      2 * v 4 + carry v (L - 5) := by
    have h := next_column_no_overflow v L 4 h4 hv.2.2.2.1 hVFlat
    rw [hFoldV.1, hLowV4, hBackV4] at h
    simpa only [Nat.add_zero, fifth_sub] using h
  have hSmall := reverse_zero_fifth_small (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    hA hB hC hUV hVR
  exact ⟨hFull, hPorts, hSmall⟩

#print axioms physical_high_fourteen_fifth_small
end P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical
