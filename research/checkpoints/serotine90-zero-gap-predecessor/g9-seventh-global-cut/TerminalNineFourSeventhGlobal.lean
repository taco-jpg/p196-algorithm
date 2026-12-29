import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles

/-! SOURCE_ONLY_UNCOMPILED.
Under the explicit low output at index6, the retained terminal row
cannot have G6=17 or18. The actual adapter derives that low output
from the existing original21+next-palindrome interface. -/
namespace P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineThirteenSeventhLowCases (a b c g x y z : Nat) : Prop :=
  (a = 5 ∧ b = 11 ∧ c = 4 ∧ g = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (a = 6 ∧ b = 12 ∧ c = 6 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
  (a = 6 ∧ b = 13 ∧ c = 7 ∧ g = 15 + z ∧ x = 1 ∧ y = 0 ∧ z ≤ 1) ∨
  (a = 7 ∧ b = 14 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0)

/-- The actual ordinary carry pattern1,0 forces a high two-flat output. -/
theorem two_flat_one_zero_seven_eight_high
    (e b d y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = 7 ∨ e = 8)
    (hEB : b = (e + 1) % 10 + (e + y) % 10)
    (hBD : d = b % 10 + (b + z) % 10) : 10 ≤ d := by
  have hE7 : 7 ≤ e := by omega
  have hE8 : e ≤ 8 := by omega
  have hBLinear : b = 2 * e + 1 + y := by omega
  have hB15 : 15 ≤ b := by omega
  have hB18 : b ≤ 18 := by omega
  have hDLinear : d + 20 = 2 * b + z := by omega
  omega

/-- Remove only the high17/18 arm; retain both neutral9 profiles. -/
theorem seventh_profiles_low_cut
    (a b c g x y z : Nat)
    (hOld : NineThirteenSeventhCases a b c g x y z)
    (hNot17 : g ≠ 17) (hNot18 : g ≠ 18) :
    (g = 9 ∨ (14 ≤ g ∧ g ≤ 16)) ∧
    NineThirteenSeventhLowCases a b c g x y z := by
  unfold NineThirteenSeventhLowCases
  rcases hOld with hFive | hFourteen | hFifteen | hSeventeen | hSeven
  · have hG : g = 9 := hFive.2.2.2.1
    exact ⟨Or.inl hG, Or.inl hFive⟩
  · have hG : g = 14 := hFourteen.2.2.2.1
    exact ⟨Or.inr ⟨by omega, by omega⟩, Or.inr (Or.inl hFourteen)⟩
  · have hG : g = 15 + z := hFifteen.2.2.2.1
    have hZ : z ≤ 1 := hFifteen.2.2.2.2.2.2
    exact ⟨Or.inr ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl hFifteen))⟩
  · have hG : g = 17 + z := hSeventeen.2.2.2.1
    have hZ : z ≤ 1 := hSeventeen.2.2.2.2.2.2
    have hBits : z = 0 ∨ z = 1 := by omega
    rcases hBits with hZero | hOne
    · exact False.elim (hNot17 (by omega))
    · exact False.elim (hNot18 (by omega))
  · have hG : g = 9 := hSeven.2.2.2.1
    exact ⟨Or.inl hG, Or.inr (Or.inr (Or.inr hSeven))⟩

/-- Preserve the complete SAME terminal ports and exclude the high pair. -/
theorem physical_terminal_nine_four_seventh_high_excluded
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPorts : NineFourSixthPorts g N)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    NineFourSixthPorts g N ∧ g 6 ≠ 17 ∧ g 6 ≠ 18 := by
  have hSaved := hPorts
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have h6 : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h5 : 5 < N := Nat.lt_trans (by decide : 5 < 6) h6
  have h6Next : 6 < N + 1 := Nat.lt_trans h6 (Nat.lt_succ_self N)
  obtain ⟨hG5, _hE4, _hB4, _hE5, _hB5,
    _hGL5, _hEL5, _hBL5, hLowG6, hLowE6, hLowB6,
    _hGB4, _hEB4, _hBB4, _hEB5, _hBB5, _hGB5, hBackG6, _hEB6, _hBB6⟩ := hPorts
  have hLowE6Named : carry e 6 = 1 := hLowE6
  have hLowB6Named : carry b 6 = 0 := hLowB6
  have hDelay5 : extended g N (N - 6) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hBackG6,
      Nat.reduceMod] using folded_delay_update g N 5 h5 hg.2.2.2.1
  have hGE : e 6 = g 6 % 10 := by
    simpa only [hLowG6, hDelay5, Nat.add_zero] using
      folded_emission_overflow g N 6 h6 hcG
  have hEB : b 6 = (e 6 + 1) % 10 + (e 6 + carry e (N - 6)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE6Named] using
      folded_emission_no_overflow e (N + 1) 6 h6Next he.2.2.2.1 hEFlat
  have hBD : d 6 = b 6 % 10 + (b 6 + carry b (N - 6)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowB6Named, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 6 h6Next hb.2.2.2.1 hBFlat
  have hY := carry_bounded e (N + 1) he.2.2.1 (N - 6)
    (Nat.le_trans (Nat.sub_le N 6) (Nat.le_succ N))
  have hZ := carry_bounded b (N + 1) hb.2.2.1 (N - 6)
    (Nat.le_trans (Nat.sub_le N 6) (Nat.le_succ N))
  have hDLow : d 6 ≤ 9 := hD6
  have hBad : e 6 = 7 ∨ e 6 = 8 → False := by
    intro hE
    have hHigh := two_flat_one_zero_seven_eight_high (e 6) (b 6) (d 6)
      (carry e (N - 6)) (carry b (N - 6)) hY hZ hE hEB hBD
    exact (by decide : ¬ (10 ≤ 9)) (Nat.le_trans hHigh hDLow)
  refine ⟨hSaved, ?_, ?_⟩
  · intro h17
    apply hBad
    exact Or.inl (by simpa only [h17, Nat.reduceMod] using hGE)
  · intro h18
    apply hBad
    exact Or.inr (by simpa only [h18, Nat.reduceMod] using hGE)

#print axioms two_flat_one_zero_seven_eight_high
#print axioms seventh_profiles_low_cut
#print axioms physical_terminal_nine_four_seventh_high_excluded
end P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
