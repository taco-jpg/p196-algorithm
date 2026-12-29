import P196.Direct196Nongrowth.Earlier000NineFourthPhysical
import P196.Direct196Nongrowth.Earlier000HighFourthPorts

/-! SOURCE_ONLY_UNCOMPILED.
The G3=13 fourth-state forces U4>=14, whereas its SAME growing predecessor
with Q3=3 forces U4<=13. This module proves the reusable scalar and
physical bounds; the actual-history composition is a separate module. -/
namespace P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

private theorem reverse_one_lower_core
    (a b x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hAB : b + 10 * ((a + 1) / 10 + 1) = 2 * a + 1 + x) :
    14 ≤ a := by
  apply Classical.byContradiction
  intro hNot
  have haLower : 9 ≤ a := by omega
  have haUpper : a ≤ 13 := by omega
  have hQ : (a + 1) / 10 = 1 := by omega
  rw [hQ] at hAB
  omega

theorem reverse_one_fifth_lower
    (a b x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hAB : b + 10 * ((a + 1) / 10 + 1) = 2 * a + 1 + x) :
    14 ≤ a := by
  exact reverse_one_lower_core a b x y hx hy hA hB hAB

private theorem fourth_sub (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem fifth_sub (L : Nat) : L - 1 - 4 = L - 5 := by omega

theorem growing_fourth_upper_of_third_three
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 3) :
    nextColumns q K 4 ≤ 13 := by
  have h3 : 3 < K := by omega
  have h4 : 4 < K := by omega
  have hBit := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hDelay : extended q K (K - 4) = (3 + carry q (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, fourth_sub, hThird] using
      folded_delay_update q K 3 h3 hq.2.2.2.1
  have hEmit := folded_emission_overflow q K 4 h4 hGrow
  rw [hDelay] at hEmit
  have hSmall : 3 + carry q (K - 4) < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hEmit
  omega

private theorem selected_thirteen
    (u v r : Nat → Nat) (L : Nat)
    (hPorts : HighFourthPorts (u 3) (v 3) (r 3) 13
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) :
    u 3 = 13 ∧ carry u (L - 4) = 1 ∧ carry v (L - 4) = 1 := by
  rcases hPorts with h13 | h14 | h15 | h16
  · exact ⟨h13.1, h13.2.2.2.2.1, h13.2.2.2.2.2.1⟩
  · have := h14.2.2.2.1
    omega
  · have := h15.2.2.2.1
    omega
  · have := h16.2.2.2.1
    omega

theorem physical000_thirteen_fifth_lower
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hFourth : FourthNineResult u L 13)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 13
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4))) :
    FourthNineResult u L 13 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 13
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    14 ≤ u 4 := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  obtain ⟨hU3, hBackU4, hBackV4⟩ := selected_thirteen u v r L hPorts
  have hLowU3 : carry u 3 = 0 := hFourth.2.2.2.2.2.1
  have hLowU4 : carry u 4 = 1 := by rw [carry, hU3, hLowU3]
  have hLowU5 : carry u 5 = (u 4 + 1) / 10 := by rw [carry, hLowU4]
  have hi : 4 < L := by omega
  have hA : 1 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hB : 1 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hAB : v 4 + 10 * ((u 4 + 1) / 10 + 1) =
      2 * u 4 + 1 + carry u (L - 5) := by
    have h := next_column_no_overflow u L 4 hi hu.2.2.2.1 hcU
    change v 4 + 10 * (carry u 5 + carry u (L - 4)) =
      2 * u 4 + carry u 4 + carry u (L - 1 - 4) at h
    simpa only [fifth_sub, hLowU5, hBackU4, hLowU4] using h
  have hx := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5)
  exact ⟨hFourth, hPorts, reverse_one_fifth_lower
    (u 4) (v 4) (carry u (L - 5)) (carry v (L - 5)) hx hy hA hB hAB⟩

#print axioms reverse_one_fifth_lower
#print axioms growing_fourth_upper_of_third_three
#print axioms physical000_thirteen_fifth_lower
end P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
