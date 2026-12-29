import P196.Direct196Nongrowth.Earlier000NineFourthScalar
import P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED.
The U3=12/reverseU4=1 profile leaves only G3=2/3/4/5. The already existing
terminal coordinate map at G3=2/3 has first coordinate18, independently of
D3. These suppliers let the original21 consumer remove the entire U3=12 arm. -/
namespace P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem twelve_reverse_one_output_small
    (a b c g x y z : Nat) (hP : FourthNineProfiles a b c g x y z)
    (hA : a = 12) (hX : x = 1) :
    b = 5 ∧ c = 11 + y ∧ g = 2 + 2 * y + z ∧
    (g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) := by
  subst a
  subst x
  obtain ⟨_ha, _hx, hy, hz, _hU, _hV, _hR, hUV, hVR, hRG⟩ := hP
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : b = 5 := by omega
  have hBQ : (b + 1) / 10 = 0 := by
    simp only [hB, Nat.reduceAdd, Nat.reduceDiv]
  rw [hBQ] at hVR
  have hC : c = 11 + y := by omega
  have hCQ : c / 10 = 1 := by omega
  rw [hCQ] at hRG
  have hG : g = 2 + 2 * y + z := by omega
  exact ⟨hB, hC, hG, by omega⟩

theorem two_three_terminal_first_eighteen
    (g x y z : Nat) (hSmall : g = 2 ∨ g = 3)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    (terminalFourthValues g x y z).1 = 18 := by
  rcases hSmall with rfl | rfl
  all_goals rcases bit_cases x hx with rfl | rfl
  all_goals rcases bit_cases y hy with rfl | rfl
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals decide

theorem physical_two_three_low_third_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 4 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hSmall : g 3 = 2 ∨ g 3 = 3)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using
      admissible_next e (N + 1) he
  have hMap := physical_terminal100_ten_nine_nine_fourth_map
    g N hg hN hg0 hg1 hg2 hcG hcE hcB
  have hPair : terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (rawD 2, rawD 3) := hMap.2
  have hFirst := congrArg (fun p : Nat × Nat => p.1) hPair
  have hForced := two_three_terminal_first_eighteen (g 3)
    (carry g (N - 4)) (carry e (N - 3)) (carry b (N - 3)) hSmall
    (carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4))
    (carry_bounded e (N + 1) he.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N)))
  have hEighteen : rawD 2 = 18 := hFirst.symm.trans hForced
  have hLow : rawD 2 ≤ 9 := hD2
  have hBad : 18 ≤ 9 := hEighteen ▸ hLow
  exact (by decide : ¬ (18 : Nat) ≤ 9) hBad

#print axioms twelve_reverse_one_output_small
#print axioms two_three_terminal_first_eighteen
#print axioms physical_two_three_low_third_impossible
end P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded
