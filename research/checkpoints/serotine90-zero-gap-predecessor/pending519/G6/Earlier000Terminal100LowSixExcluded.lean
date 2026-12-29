import P196.Direct196Nongrowth.Earlier000Terminal100LowFourFiveExcluded
import P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The entire prior21-input SAME-history contract is retained.
The complete low4/5 exclusion is retained; output6 is excluded with no new premise. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
open P196.Direct196Nongrowth.Earlier000Terminal100LowFourFiveExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem thirteen_input_second_predecessor
    (s q u : Nat → Nat) (J K : Nat)
    (h : AncestorFourthFourBranches s q u J K) (hU : u 3 = 13) : q 3 = 3 := by
  rcases h with h9 | h12 | h13 | h14
  · have hOther := h9.2.2.1
    omega
  · have hOther := h12.2.2.1
    omega
  · exact h13.2.1
  · have hOther := h14.2.2.1
    omega

theorem actual196000_terminal100_low_six_excluded
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hD2 : columnSum d Z 2 ≤ 9) :
    ((((TerminalFourthNineContract T L W Z p g d ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6 := by
  have hOld := actual196000_terminal100_low_four_five_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  have hBase := hOld.1
  refine ⟨hOld, ?_⟩
  intro hG6
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hFourth : FourthNineResult u L (columnSum g W 3) :=
    hBase.1.1.1.2
  have hPorts : FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  have hU13 : u 3 = 13 :=
    (low_six_fourth_profiles (u 3) (v 3) (r 3) (columnSum g W 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hG6).2.1
  obtain ⟨a, K, e, J, b, H, hWitness, _hSBound, hBranches, _hBoundary⟩ := hBase.2
  obtain ⟨ha, _he, _hb, hHistory, hProfile,
    _hAge, _hH6, _hWidth, _hIncoming, _hMap, _hWidth3, _hWhole3, _hTail⟩ := hWitness
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, _hMapS,
    _hIterWidth, _hIterMap, hQ, _hS⟩ := hHistory
  have hJ7 : 7 ≤ J := hProfile.1
  have hK5 : 5 ≤ K := by omega
  have hL5 : 5 ≤ L := by omega
  have hQ3 : columnSum a K 3 = 3 :=
    thirteen_input_second_predecessor (columnSum e J) (columnSum a K)
      u J K hBranches hU13
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hLower := growing_fourth_lower_of_third_three (columnSum a K) K
    hq hK5 hQ.1 hQ3
  rw [hMapQ 4 (by omega)] at hLower
  exact physical_six_impossible u L (columnSum g W 3)
    hu hL5 hcU hcV hFourth hG6 hLower

#print axioms actual196000_terminal100_low_six_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
