import Lean
import P196.Direct196Nongrowth.Earlier000TenFourthFourSeed

/-! SOURCE_ONLY_UNCOMPILED.
The SAME U4=9,U5=15 ancestry selects Q4=15,S4=17,Q5=18.
The original growing Q map then gives U6>=8. The inner reverse Q6
carry is retained as its actual bounded bit; it is not asserted to be zero. -/
namespace P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedTenFourNineCases[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000TenFourthFourSeed
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem six_source_fifteen_core
    (s q x y z : Nat) (hs : s ≤ 13)
    (hx : x ≤ 1) (hz : z ≤ 1)
    (hS : 1 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = q % 10 + (6 + y) % 10) : False := by
  have hS9 : 9 ≤ s := by omega
  have hSLow : (s + 1) / 10 = 1 := by omega
  have hBalance : q + 20 = 2 * s + 1 + x := by
    have hM1 := Nat.mod_add_div (s + 1) 10
    have hM2 := Nat.mod_add_div (s + x) 10
    omega
  have hQ8 : q ≤ 8 := by omega
  have hY : y = 0 := by omega
  have hMod : q % 10 = q := Nat.mod_eq_of_lt (by omega)
  rw [hMod, hY] at hQU
  simp only [Nat.add_zero, Nat.reduceMod] at hQU
  omega

theorem six_source_fifteen_impossible
    (s q x y z : Nat) (hs : s ≤ 13)
    (hx : x ≤ 1) (hz : z ≤ 1)
    (hS : 1 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = q % 10 + (6 + y) % 10) : False := by
  exact six_source_fifteen_core s q x y z hs hx hz hS hSQ hQ hQU

private theorem fifteen_source_core
    (q y z : Nat) (hq : q ≤ 18) (hy : y ≤ 1) (hz : z ≤ 1)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = (q + 1) % 10 + (15 + y) % 10) :
    q = 18 ∧ y = 1 := by
  have hDigit : (q + 1) % 10 ≤ 9 := by omega
  have hDelay : (15 + y) % 10 = 5 + y := by omega
  rw [hDelay] at hQU
  have hY : y = 1 := by omega
  have hQ9 : 9 ≤ q := by omega
  have hQuot : (q + 1) / 10 = 1 := by omega
  have hM := Nat.mod_add_div (q + 1) 10
  exact ⟨by omega, hY⟩

theorem fifteen_growing_source_eighteen
    (q y z : Nat) (hq : q ≤ 18) (hy : y ≤ 1) (hz : z ≤ 1)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = (q + 1) % 10 + (15 + y) % 10) :
    q = 18 ∧ y = 1 := by
  exact fifteen_source_core q y z hq hy hz hQ hQU

private theorem eighteen_delayed_lower
    (a z u : Nat) (hz : z ≤ 1)
    (hEmit : u = (a + 1) % 10 + (18 + z) % 10) : 8 ≤ u := by
  have hDelay : (18 + z) % 10 = 8 + z := by omega
  rw [hDelay] at hEmit
  omega

private theorem active_seventh_widths (J K L : Nat) (hJ : 7 ≤ J)
    (hKJ : K = J) (hLK : L = K + 1) :
    5 < J ∧ 4 < K ∧ 5 < K ∧ 6 < K ∧ 5 < L ∧ 6 < L := by omega

theorem physical_nine_fifteen_ancestor_seventh_lower
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hJ : 7 ≤ J) (hU4 : u 4 = 9) (hU5 : u 5 = 15)
    (hSUpper : s 5 ≤ s 4 + 1) :
    AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧
    q 4 = 15 ∧ s 4 = 17 ∧ q 5 = 18 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ 8 ≤ u 6 := by
  have hSavedHistory := hHistory
  have hSavedAncestor := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hWidth, _hWhole, hQ, hS⟩ := hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, hSL5,
    _hQB4, _hFlat4, _hGrow4, hCases, _hEighteen⟩ := hAncestor
  obtain ⟨h5J, h4K, h5K, h6K, h5L, h6L⟩ :=
    active_seventh_widths J K L hJ hKJ hLK
  have hSReverse : carry s (J - 5) = (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hSQ : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL5] using
      (hMapS 5 h5K).symm.trans
        (folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hS.1)
  have hQReverse : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay5 : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hQU5 : 15 = (q 5 + carry q 5) % 10 +
      (q 4 + carry q (K - 5)) % 10 := by
    simpa only [hDelay5, hU5] using
      (hMapQ 5 h5L).symm.trans (folded_emission_overflow q K 5 h5K hQ.1)
  have hCases9 : TenElevenAncestorCases 9 (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) := by
    simpa only [hU4] using hCases
  rcases savedTenFourNineCases[nine_ancestor_cases] (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases9 with hSix | hFifteen
  · obtain ⟨hQ4, hS4, _hQB4, hSB5, hQL5⟩ := hSix
    have hS13 : s 5 ≤ 13 := by
      simpa only [hS4, Nat.reduceAdd] using hSUpper
    exact False.elim (six_source_fifteen_impossible (s 5) (q 5)
      (carry s (J - 6)) (carry q (K - 5)) (carry q (K - 6)) hS13
      (carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6))
      (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
      (by simpa only [hSB5] using hSReverse) hSQ hQReverse
      (by simpa only [hQ4, hQL5, Nat.add_zero] using hQU5))
  · obtain ⟨hQ4, hS4, _hQB4, _hSB5, hQL5⟩ := hFifteen
    obtain ⟨hQ5, hQB5⟩ := fifteen_growing_source_eighteen
      (q 5) (carry q (K - 5)) (carry q (K - 6))
      (hq.2.2.1 5 h5K)
      (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
      (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
      hQReverse (by simpa only [hQ4, hQL5] using hQU5)
    have hQL6 : carry q 6 = 1 := by
      change (q 5 + carry q 5) / 10 = 1
      simp only [hQ5, hQL5, Nat.reduceAdd, Nat.reduceDiv]
    have hDelay6 : extended q K (K - 6) =
        (18 + carry q (K - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hQ5] using
        folded_delay_update q K 5 h5K hq.2.2.2.1
    have hQU6 : u 6 = (q 6 + 1) % 10 +
        (18 + carry q (K - 6)) % 10 := by
      simpa only [hQL6, hDelay6] using
        (hMapQ 6 h6L).symm.trans (folded_emission_overflow q K 6 h6K hQ.1)
    exact ⟨hSavedHistory, hSavedAncestor, hQ4, hS4, hQ5, hQB5, hQL6,
      eighteen_delayed_lower (q 6) (carry q (K - 6)) (u 6)
        (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)) hQU6⟩

#print axioms six_source_fifteen_impossible
#print axioms fifteen_growing_source_eighteen
#print axioms physical_nine_fifteen_ancestor_seventh_lower
end P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh
