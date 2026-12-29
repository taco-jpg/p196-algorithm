import P196.Direct196Nongrowth.Earlier000Terminal100SevenFourSixthExcluded
import P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
The entire original global23 U5=4 exclusion is retained literally.
On the SAME original rows, G3=7 also excludes U5=7. Existing hpal supplies
all low D coordinates; no D5/D6 assumption is added to the actual contract. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SevenSevenSixthExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100LowSevenFifth
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.TerminalSevenFifthConsequence
open P196.Direct196Nongrowth.Earlier000Terminal100SevenTerminalFifth
open P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
open P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000SevenFourSixthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100SevenFourSixthExcluded
open P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_seven_seven_sixth_excluded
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
    (hD2 : columnSum d Z 2 ≤ 9) 
    (hD3 : columnSum d Z 3 ≤ 9)
    (hpal : Palindrome (orbit 196 (T + 1))) :
    (
    ((
    ((((((TerminalFourthNineContract T L W Z p g d ∧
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
    columnSum g W 3 ≠ 6) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
        carry (columnSum b H) (H - 4) = 1)) ∧
      (columnSum g W 3 = 7 →
        SevenActualTerminalPorts g d W Z ∧
        SevenMatchedFifth (columnSum e J) (columnSum a K)
          (columnSum p L) (columnSum g W) J K L))) ∧
    (columnSum g W 3 = 7 → ActualSevenFifthResult g d W Z)) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 7 → SevenGlobalFifthResult p g d L W Z)) ∧
    (columnSum g W 3 = 7 → columnSum p L 5 ≠ 4)) ∧
    (columnSum g W 3 = 7 → columnSum p L 5 ≠ 7) := by
  have hPrevious := actual196000_terminal100_seven_four_sixth_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  have hOld := hPrevious.1
  refine ⟨hPrevious, ?_⟩
  intro hG7 hU5
  have hSevenOriginal := hOld.1.1
  have hTerminal := hSevenOriginal.2.1
  have hPrior := hTerminal.1.1
  have hParents := hPrior.1.1
  have hWL : W = L := hParents.1.1
  subst W
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := columnSum g L
  let rawE := nextColumns rawG L
  let rawB := nextColumns rawE (L + 1)
  let rawD := nextColumns rawB (L + 1)
  have hAllLow : ∀ i, i < Z → columnSum d Z i ≤ 9 := hOld.2.2.1
  have hGlobal : SevenGlobalFifthResult p g d L L Z := hOld.2.2.2.2 hG7
  obtain ⟨hG4, hU4, hV4, hR4, _hUBack5, hVBack5, hRBack5,
    hE4, hEBack5, hB4, _hBBackEq, _hTerminalCases⟩ := hGlobal
  have hTerminalPorts := hOld.1.2 hG7
  change rawE 3 = 17 ∧ carry rawE 4 = 1 ∧ carry rawB 4 = 1 ∧
    carry rawE (L - 3) = 0 ∧
    SevenFifthTerminalScalars (rawG 4) (rawE 4) (rawB 4)
      (columnSum d Z 3) (columnSum d Z 4)
      (carry rawE (L - 4)) (carry rawB (L - 4))
      (carry rawB (L - 3)) at hTerminalPorts
  have hELow4 : carry rawE 4 = 1 := hTerminalPorts.2.1
  have hBLow4 : carry rawB 4 = 1 := hTerminalPorts.2.2.1
  obtain ⟨a, K, e, J, b, H, hSame, hCase⟩ := hSevenOriginal.2.2
  let q := columnSum a K
  have hMatched := (hCase hG7).2
  obtain ⟨_hS3, _hQ3, _hU3, hQ4, _hQBack4, hQLow4,
    _hS4, _hSBack5, _hSLow4, _hSLow5, _hEq, _hProfiles⟩ := hMatched
  have hWitness := hSame.1
  obtain ⟨ha, _he, _hb, hHistory, hProfile,
    _hAge, _hH6, _hWidth, _hIncoming, _hMapB, _hWidth3, _hWhole3, _hTail⟩ := hWitness
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, _hMapS,
    _hIterWidth, _hIterMap, hQ, _hS⟩ := hHistory
  have hJ7 : 7 ≤ J := hProfile.1
  have hK7 : 7 ≤ K := by omega
  have hL8 : 8 ≤ L := by omega
  have hq : Admissible K q := canonical_admissible _ _ _ ha
  have hQLow5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hQ4, hQLow4]
  have hQPorts := physical_growing_seven_next_ports q u K L
    hq hK7 hLK hQ.1 hMapQ hQ.2.2.1 hQ4 hQLow5 hU5
  have hU6 : 6 ≤ u 6 := hQPorts.2.1
  have hRaise : u 6 = 6 → 9 ≤ u 7 := by
    intro hSix
    exact (hQPorts.2.2 hSix).2.2.2.2
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hRawG : Admissible L rawG := canonical_admissible _ _ _ hg
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hUFlat, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have hULow4Bit := carry_bounded u L hu.2.2.1 4 (by omega)
  have hVLow4Bit := carry_bounded v L hv.2.2.1 4 (by omega)
  have hRLow4Bit := carry_bounded r L hr.2.2.1 4 (by omega)
  have hGLow4Bit := carry_bounded rawG L hRawG.2.2.1 4 (by omega)
  have hULow5 : carry u 5 = 0 := by
    change (u 4 + carry u 4) / 10 = 0
    rw [hU4]
    omega
  have hVLow5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hV4]
    omega
  have hRLow5 : carry r 5 = 1 := by
    change (r 4 + carry r 4) / 10 = 1
    rw [hR4]
    omega
  have hGLow5 : carry rawG 5 = 1 := by
    change (rawG 4 + carry rawG 4) / 10 = 1
    rw [hG4]
    omega
  have hELow5 : carry rawE 5 = 1 := by
    change (rawE 4 + carry rawE 4) / 10 = 1
    rw [hE4, hELow4]
  have hBLow5 : carry rawB 5 = 1 := by
    change (rawB 4 + carry rawB 4) / 10 = 1
    rw [hB4, hBLow4]
  have hState : SevenFourSeedState u rawG L :=
    ⟨hULow5, hVLow5, hRLow5, hVBack5, hRBack5,
      hG4, hGLow5, hELow5, hBLow5⟩
  have hMapG : ∀ i, i < L → nextColumns r L i = rawG i := by
    intro i hi
    have hm := hParents.1.2.1 i hi
    change (iterPairs u L 3).2 i = rawG i at hm
    simpa only [iterPairs, nextWidth, hUFlat, hVFlat, hRFlat, if_true] using hm
  have hFlags := actual196_later_nongrowth_flags T L g (by omega) hg hcG hlater
  have hGrow : carry rawG L = 1 := hcG
  have hEFlat : carry rawE (L + 1) = 0 := hFlags.1
  have hBFlat : carry rawB (L + 1) = 0 := hFlags.2.1
  have hIter : iterPairs rawG L 3 = (L + 1, rawD) := by
    simp only [iterPairs, nextWidth, hGrow, Nat.one_ne_zero, if_false,
      hEFlat, hBFlat, if_true]
    rfl
  have hFinal := hPrior.2.1
  have hWidth : Z = L + 1 := hFinal.2.1
  have h5Z : 5 < Z := by omega
  have h6Z : 6 < Z := by omega
  have hMapD : ∀ i, i < Z → rawD i = columnSum d Z i := by
    intro i hi
    have hm := hFinal.2.2.1 i hi
    change (iterPairs rawG L 3).2 i = columnSum d Z i at hm
    simpa only [hIter] using hm
  have hD5Raw : rawD 5 ≤ 9 := by
    simpa only [hMapD 5 h5Z] using hAllLow 5 h5Z
  have hD6Raw : rawD 6 ≤ 9 := by
    simpa only [hMapD 6 h6Z] using hAllLow 6 h6Z
  have hHead : rawG 0 ≠ 9 := by
    intro hNine
    have hFalse : (10 : Nat) = 9 := hG.symm.trans hNine
    cases hFalse
  exact physical_seven_seven_sixth_impossible u rawG L hu hRawG hL8
    hUFlat hVFlat hRFlat hMapG hGrow hEFlat hBFlat hHead hState
    hEBack5 hU5 hU6 hRaise hD5Raw hD6Raw

#print axioms actual196000_terminal100_seven_seven_sixth_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100SevenSevenSixthExcluded
