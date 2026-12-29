import P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
import P196.Direct196Nongrowth.Earlier000TenElevenFifth

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The original21 inputs and the complete original ancestor-four-branches result
are retained literally. The new implication uses the SAME supplied p and g,
and the SAME existing canonical Q witness and active Q-to-U map.
No D3/D4, additional age, incoming mode, or width premise is introduced. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem fifth_active (L : Nat) (hL : 5 ≤ L) : 4 < L := by omega

private theorem select_q_third
    (s q u : Nat → Nat) (J K : Nat)
    (h : AncestorFourthFourBranches s q u J K) (hU : u 3 = 13) :
    q 3 = 3 := by
  rcases h with h9 | h12 | h13 | h14
  · have hU9 := h9.2.2.1
    omega
  · have hU12 := h12.2.2.1
    omega
  · exact h13.2.1
  · have hU14 := h14.2.2.1
    omega

theorem actual196000_terminal100_ten_eleven_fifth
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
    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
    ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
      TenElevenFifthResult (columnSum p L) L
        (columnSum g W 3) (columnSum g W 4)) := by
  have hOld := actual196000_terminal100_ancestor_four_branches
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  have hThird : TerminalThirdNineContract T L W Z p g d := hOld.1.1.1.1
  have hFourth : FourthNineResult (columnSum p L) L (columnSum g W 3) :=
    hOld.1.1.1.2
  refine ⟨hOld, ?_⟩
  intro hCase
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := nextColumns r L
  have hParents := hThird.1.1
  have hL5 : 5 ≤ L := hThird.1.2.1
  have hiL : 4 < L := fifth_active L hL5
  have hWidth : W = L := hParents.1.1
  have hW5 : 5 ≤ W := by simpa only [hWidth] using hL5
  have hiW : 4 < W := fifth_active W hW5
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  change carry u L = 0 at hcU
  change carry (nextColumns u L) L = 0 at hcV
  change carry (nextColumns (nextColumns u L) L) L = 0 at hcR
  have hMap : ∀ i, i < W → rawG i = columnSum g W i := by
    intro i hi
    have h := hParents.1.2.1 i hi
    change (iterPairs u L 3).2 i = columnSum g W i at h
    simpa only [iterPairs, nextWidth, hcU, hcV, hcR, if_true] using h
  have hP : FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  have hSelected := ten_eleven_fourth_ports (u 3) (v 3) (r 3)
    (columnSum g W 3) (carry u (L - 4)) (carry v (L - 4))
    (carry r (L - 4)) hP hCase
  have hU3 : u 3 = 13 := hSelected.2.1
  obtain ⟨a, K, e, J, b, H, hWitness, _hSBound, hBranches, _hBoundary⟩ := hOld.2
  obtain ⟨ha, _he, _hb, hHistory, hProfile, _hAge, _hH6, _hJH,
    _hGrowB, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hWitness
  obtain ⟨_hK3, _hJ3, _hLK, hKJ, hMapQ, _hMapS,
    _hWidthSQ, _hWholeSQ, hQ, _hS⟩ := hHistory
  have hK7 : 7 ≤ K := by simpa only [hKJ] using hProfile.1
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 7) hK7
  have hQ3 : columnSum a K 3 = 3 :=
    select_q_third (columnSum e J) (columnSum a K) u J K hBranches hU3
  have hUpper := growing_fourth_upper_of_third_three (columnSum a K) K
    (canonical_admissible (orbit 196 (T - 7)) a K ha) hK5 hQ.1 hQ3
  have hUpperU : u 4 ≤ 13 := by
    simpa only [hMapQ 4 hiL] using hUpper
  have hPhysical := physical000_ten_eleven_fifth u L (columnSum g W 3)
    hu hL5 hcU hcV hcR hFourth hCase hUpperU
  have hResult := hPhysical.2
  change TenElevenFifthResult u L (columnSum g W 3) (rawG 4) at hResult
  rw [hMap 4 hiW] at hResult
  exact hResult

#print axioms actual196000_terminal100_ten_eleven_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth
