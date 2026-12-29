import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh
import P196.Direct196Nongrowth.TerminalNineFourSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
Retain the original seventh-column choices and match the SAME U/V/R/G
columns with the original terminal carry constraints. No new terminal
low-column or next-palindrome hypothesis is used. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineThirteenSeventhCases (a b c g x y z : Nat) : Prop :=
  (a = 5 ∧ b = 11 ∧ c = 4 ∧ g = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (a = 6 ∧ b = 12 ∧ c = 6 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
  (a = 6 ∧ b = 13 ∧ c = 7 ∧ g = 15 + z ∧ x = 1 ∧ y = 0 ∧ z ≤ 1) ∨
  (a = 6 ∧ b = 13 ∧ c = 8 ∧ g = 17 + z ∧ x = 1 ∧ y = 1 ∧ z ≤ 1) ∨
  (a = 7 ∧ b = 14 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0)

/-- Original terminal reverse constraints remove the intermediate values10..13. -/
theorem terminal_seventh_range
    (g e b x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hG18 : g ≤ 18)
    (hGReverse : 1 = (g + x) / 10)
    (hBReverse : 1 = (b + z) / 10)
    (hGE : e = g % 10)
    (hEB : b = (e + 1) % 10 + (e + y) % 10) :
    g = 9 ∨ (14 ≤ g ∧ g ≤ 18) := by
  by_cases hNine : g = 9
  · exact Or.inl hNine
  · have hG10 : 10 ≤ g := by omega
    have hE8 : e ≤ 8 := by omega
    have hLinear : b = 2 * e + 1 + y := by omega
    have hE4 : 4 ≤ e := by omega
    exact Or.inr ⟨by omega, hG18⟩

/-- The SAME original terminal row keeps its full ports and excludes10..13. -/
theorem physical_terminal_nine_four_seventh_range
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hPorts : NineFourSixthPorts g N) :
    NineFourSixthPorts g N ∧ (g 6 = 9 ∨ (14 ≤ g 6 ∧ g 6 ≤ 18)) := by
  have hSaved := hPorts
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have h6 : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h5 : 5 < N := Nat.lt_trans (by decide : 5 < 6) h6
  have h6Next : 6 < N + 1 := Nat.lt_trans h6 (Nat.lt_succ_self N)
  have hNext6 : N + 1 - 6 = N - 5 := by omega
  obtain ⟨hG5, _hE4, _hB4, _hE5, _hB5,
    _hGL5, _hEL5, _hBL5, hLowG6, hLowE6, _hBL6,
    _hGB4, _hEB4, _hBB4, _hEB5, _hBB5, _hGB5, hBackG6, _hEB6, hBackB6⟩ := hPorts
  have hLowE6Named : carry e 6 = 1 := hLowE6
  have hBackB6Named : carry b (N - 5) = 1 := hBackB6
  have hDelay5 : extended g N (N - 6) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hBackG6,
      Nat.reduceMod] using folded_delay_update g N 5 h5 hg.2.2.2.1
  have hGE : e 6 = g 6 % 10 := by
    simpa only [hLowG6, hDelay5, Nat.add_zero] using
      folded_emission_overflow g N 6 h6 hcG
  have hGReverse : 1 = (g 6 + carry g (N - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackG6] using
      (folded_carry_transition g N 6 h6 hg.2.2.2.1).2
  have hBReverse : 1 = (b 6 + carry b (N - 6)) / 10 := by
    simpa only [hNext6, Nat.add_sub_cancel, hBackB6Named] using
      (folded_carry_transition b (N + 1) 6 h6Next hb.2.2.2.1).2
  have hEB : b 6 = (e 6 + 1) % 10 + (e 6 + carry e (N - 6)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE6Named] using
      folded_emission_no_overflow e (N + 1) 6 h6Next he.2.2.2.1 hEFlat
  have hX := carry_bounded g N hg.2.2.1 (N - 7) (Nat.sub_le N 7)
  have hY := carry_bounded e (N + 1) he.2.2.1 (N - 6)
    (Nat.le_trans (Nat.sub_le N 6) (Nat.le_succ N))
  have hZ := carry_bounded b (N + 1) hb.2.2.1 (N - 6)
    (Nat.le_trans (Nat.sub_le N 6) (Nat.le_succ N))
  exact ⟨hSaved, terminal_seventh_range (g 6) (e 6) (b 6)
    (carry g (N - 7)) (carry e (N - 6)) (carry b (N - 6))
    hX hY hZ (hg.2.2.1 6 h6) hGReverse hBReverse hGE hEB⟩

/-- Match all surviving upstream rows while retaining each actual inner carry. -/
theorem flat_seventh_matched_profiles
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hChoices : a = 5 ∨ a = 6 ∨ a = 7)
    (hRange : g = 9 ∨ (14 ≤ g ∧ g ≤ 18)) :
    NineThirteenSeventhCases a b c g x y z := by
  have hA5 : 5 ≤ a := by omega
  have hA7 : a ≤ 7 := by omega
  have hAX : a + x ≤ 9 := by omega
  have hABLinear : b = 2 * a + x := by omega
  have hB10 : 10 ≤ b := by omega
  have hB15 : b ≤ 15 := by omega
  have hC9 : c ≤ 9 := by omega
  have hBCLinear : c + 20 = 2 * b + 1 + y := by omega
  unfold NineThirteenSeventhCases
  rcases hChoices with hFive | hSix | hSeven
  · have hC8 : c ≤ 8 := by omega
    have hCGLinear : g = 2 * c + 1 + z := by omega
    have hX : x = 1 := by omega
    have hY : y = 1 := by omega
    have hZ : z = 0 := by omega
    exact Or.inl ⟨hFive, by omega, by omega, by omega, hX, hY, hZ⟩
  · have hC8 : c ≤ 8 := by omega
    have hCGLinear : g = 2 * c + 1 + z := by omega
    have hXCases : x = 0 ∨ x = 1 := by omega
    rcases hXCases with hX | hX
    · have hY : y = 1 := by omega
      have hZ : z = 1 := by omega
      exact Or.inr (Or.inl ⟨hSix, by omega, by omega, by omega, hX, hY, hZ⟩)
    · have hYCases : y = 0 ∨ y = 1 := by omega
      rcases hYCases with hY | hY
      · exact Or.inr (Or.inr (Or.inl
          ⟨hSix, by omega, by omega, by omega, hX, hY, hz⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hSix, by omega, by omega, by omega, hX, hY, hz⟩)))
  · have hX : x = 0 := by omega
    have hY : y = 0 := by omega
    have hC : c = 9 := by omega
    have hZ : z = 0 := by omega
    have hG : g = 9 := by
      simpa only [hC, hZ, Nat.reduceAdd, Nat.reduceMod] using hCG
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hSeven, by omega, hC, hG, hX, hY, hZ⟩)))

/-- Keep the whole original choice result and append the matched actual rows. -/
theorem physical_nine_thirteen_four_seventh_profiles
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : NineThirteenFourUpstream u L)
    (hRange : nextColumns (nextColumns (nextColumns u L) L) L 6 = 9 ∨
      (14 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6 ∧
       nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 18)) :
    (NineThirteenFourUpstream u L ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7)) ∧
    NineThirteenSeventhCases (u 6) (nextColumns u L 6)
      (nextColumns (nextColumns u L) L 6)
      (nextColumns (nextColumns (nextColumns u L) L) L 6)
      (carry u (L - 7)) (carry (nextColumns u L) (L - 7))
      (carry (nextColumns (nextColumns u L) L) (L - 7)) := by
  have hLower : 9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6 := by
    rcases hRange with hNine | ⟨hFourteen, _hUpper⟩
    · omega
    · exact Nat.le_trans (by decide : 9 ≤ 14) hFourteen
  have hSaved := physical_nine_thirteen_four_seventh_choices
    u L hu hL hcU hcV hcR hOld hLower
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have h6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  obtain ⟨_hU4, _hU5, _hV4, _hR4, _hV5, _hR5,
    _hLowU5, _hLowV5, _hLowR5, _hBackU5, _hBackV5, _hBackR5,
    hLowU6, hLowV6, hLowR6, _hBackU6, _hBackV6, hBackR6⟩ := hOld
  have hLowV6Named : carry v 6 = 1 := hLowV6
  have hLowR6Named : carry r 6 = 1 := hLowR6
  have hBackR6Named : carry r (L - 6) = 0 := hBackR6
  have hX := carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hY := carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hZ := carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hRReverse : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR6Named] using
      (folded_carry_transition r L 6 h6 hr.2.2.2.1).2
  have hUV : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6 hu.2.2.2.1 hcU
  have hVR : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV6Named] using
      folded_emission_no_overflow v L 6 h6 hv.2.2.2.1 hVFlat
  have hRG : nextColumns r L 6 =
      (r 6 + 1) % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR6Named] using
      folded_emission_no_overflow r L 6 h6 hr.2.2.2.1 hRFlat
  have hCases := flat_seventh_matched_profiles (u 6) (v 6) (r 6)
    (nextColumns r L 6) (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
    hX hY hZ hRReverse hUV hVR hRG hSaved.2 hRange
  exact ⟨hSaved, hCases⟩

#print axioms terminal_seventh_range
#print axioms physical_terminal_nine_four_seventh_range
#print axioms flat_seventh_matched_profiles
#print axioms physical_nine_thirteen_four_seventh_profiles
end P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
