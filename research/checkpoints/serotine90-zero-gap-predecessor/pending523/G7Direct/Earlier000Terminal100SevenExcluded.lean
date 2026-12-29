import P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalFifth
import P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor
import P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete earliest original23 global G7 result.
Its SAME B -> S -> Q -> U history has S3=11,S4=9,Q4=0. The new boundary
gives S5<=10 and U5<=2, contradicting the existing compact flat-sixth
candidate theorem. The later U5=4 and U5=7 actual exclusions are not imports.
The sole genuine-global hypothesis remains the original next palindrome. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SevenExcluded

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
open P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor
open P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem candidates_above_two (a : Nat)
    (h : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) : ¬ a ≤ 2 := by omega

theorem actual196000_terminal100_seven_excluded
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
    (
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
    (columnSum g W 3 = 7 → SevenGlobalFifthResult p g d L W Z)
    ) ∧ columnSum g W 3 ≠ 7 := by
  have hOld := actual196000_terminal100_seven_global_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG7
  let u := columnSum p L
  let v := nextColumns u L
  have hSevenOriginal := hOld.1.1
  have hGlobal : SevenGlobalFifthResult p g d L W Z := hOld.2.2.2.2 hG7
  obtain ⟨_hG4, hU4, hV4, _hR4, hUBack5, hVBack5, hRBack5,
    _hE4, _hEBack5, _hB4, _hBBackEq, _hTerminalCases⟩ := hGlobal
  obtain ⟨a, K, e, J, b, H, hSame, hCase⟩ := hSevenOriginal.2.2
  let q := columnSum a K
  let s := columnSum e J
  let rawB := columnSum b H
  have hMatched := (hCase hG7).2
  obtain ⟨hS3, _hQ3, _hU3, hQ4, _hQBack4, hQLow4,
    hS4, hSBack5, _hSLow4, hSLow5, _hEq, _hProfiles⟩ := hMatched
  have hWitness := hSame.1
  obtain ⟨ha, he, hb, hHistory, hProfile,
    _hAge, hH6, _hJH, hIncoming, hMapB, _hWidth3, _hWhole3, _hTail⟩ := hWitness
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIterWidth, _hIterMap, hQ, hS⟩ := hHistory
  have hJ7 : 7 ≤ J := hProfile.1
  have hJ6 : 6 ≤ J := Nat.le_trans (by decide : 6 ≤ 7) hJ7
  have hK6 : 6 ≤ K := hKJ.symm ▸ hJ6
  have hL6 : 6 ≤ L := by
    simpa only [hLK] using Nat.le_trans hK6 (Nat.le_succ K)
  have h3J : 3 < J := Nat.lt_of_lt_of_le (by decide : 3 < 6) hJ6
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 6) hJ6
  have h5J : 5 < J := Nat.lt_of_lt_of_le (by decide : 5 < 6) hJ6
  have hq : Admissible K q := canonical_admissible _ _ _ ha
  have hs : Admissible J s := canonical_admissible _ _ _ he
  have hRawB : Admissible H rawB := canonical_admissible _ _ _ hb
  have hMapBS : ∀ i, i < J → nextColumns rawB H i = s i := hMapB
  have hS3Raw : nextColumns rawB H 3 = 11 := (hMapBS 3 h3J).trans hS3
  have hS4Raw : nextColumns rawB H 4 = 9 := (hMapBS 4 h4J).trans hS4
  have hBoundary := growing_eleven_nine_next_le_ten
    rawB H hRawB hH6 hIncoming hS3Raw hS4Raw
  have hS5 : s 5 ≤ 10 := by
    simpa only [hMapBS 5 h5J] using hBoundary.2.2.2
  have hQLow5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hQ4, hQLow4]
  have hUpper := physical_flat_nine_zero_growing_next_upper
    s q u J K L hs hq hJ6 hKJ hLK hS.1 hQ.1 hMapS hMapQ
    hS5 hSLow5 hSBack5 hQ4 hQLow5
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hUFlat, if_true] using admissible_next u L hu
  have h4L : 4 ≤ L := Nat.le_trans (by decide : 4 ≤ 6) hL6
  have hULow4Bit := carry_bounded u L hu.2.2.1 4 h4L
  have hVLow4Bit := carry_bounded v L hv.2.2.1 4 h4L
  have hULow5 : carry u 5 = 0 := by
    change (u 4 + carry u 4) / 10 = 0
    rw [hU4]
    exact Nat.div_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hULow4Bit 3) (by decide : 3 + 1 < 10))
  have hVLow5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hV4]
    exact Nat.div_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hVLow4Bit 7) (by decide : 7 + 1 < 10))
  have hCandidates := physical_flat_sixth_four_candidates
    u L hu hL6 hUFlat hVFlat hULow5 hVLow5 hUBack5 hVBack5 hRBack5
  exact candidates_above_two (u 5) hCandidates hUpper.2.2

#print axioms actual196000_terminal100_seven_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100SevenExcluded
