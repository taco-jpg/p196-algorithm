import P196.Direct196Nongrowth.Earlier000Terminal100TenFifteenExcluded
import P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction
import P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh
import P196.Direct196Nongrowth.TerminalTenThreeSixthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole latest original23 parent and exclude G3=10,G4=3.
The SAME original ancestry gives U5<=15 and later U6>=8; the SAME terminal
lowD4 gives G5=6 or15. Exact upper maps force G5=6,G6<=1, which the
terminal reverseE6 carry excludes. No new actual premise is introduced. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenThreeExcluded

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
open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
open P196.Direct196Nongrowth.Earlier000TenFourthFourSeed
open P196.Direct196Nongrowth.TerminalTenFourNineObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

open P196.Direct196Nongrowth.Earlier000Terminal100TenFourExcluded
open P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction
open P196.Direct196Nongrowth.Earlier000TenFourthSixObstruction
open P196.Direct196Nongrowth.TerminalTenSixHighObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100TenSixExcluded
open P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry
open P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction
open P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

open P196.Direct196Nongrowth.Earlier000Terminal100TenTwelveExcluded
open P196.Direct196Nongrowth.Earlier000TenFourthThirteenObstruction
open P196.Direct196Nongrowth.Earlier000TenFourthFifteenObstruction
open P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100TenFifteenExcluded
open P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction
open P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh
open P196.Direct196Nongrowth.TerminalTenThreeSixthObstruction

theorem actual196000_terminal100_ten_three_excluded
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
    (hpal : Palindrome (orbit 196 (T + 1))) :(
    ((

    (
    ((    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
        (columnSum g W 3) (columnSum g W 4))) ∧
    (∃ a K e J b H,
      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5)))) ∧
    (∃ a K e J b H,
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        TenElevenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 4)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 6)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 12)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 15)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 3) := by
  have hOld := actual196000_terminal100_ten_fifteen_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG10 hG4
  have hBase := hOld.1.1.1
  have hStrong := hBase.1
  have hTerminal := hBase.2.1
  have hPrevious : TerminalThirdNineContract T L W Z p g d := hTerminal.1.1
  have hLow4 : columnSum d Z 4 ≤ 9 := hBase.2.2.2.2.1
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  obtain ⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inl hG10
  have hSelected := hSame.2 hCase
  obtain ⟨_hSRange, hWidths, _hBPorts, _hB4, _hSLower, hSUpper⟩ := hGrow hCase
  obtain ⟨ha, he, _hb, hHistory, _hProfile, _hAge, _hH6, _hJH,
    _hIncoming, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hSame.1.1
  have hJ6 : 6 ≤ J := Nat.le_trans (by decide : 6 ≤ 9) hWidths.2.1
  have hJ7 : 7 ≤ J := Nat.le_trans (by decide : 7 ≤ 9) hWidths.2.1
  have hL6 : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 10) hWidths.2.2.2
  have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hWidths.2.2.2
  have hP : TenElevenFifthResult u L 10 3 := by
    simpa only [hG10, hG4] using hSelected.1
  have hFifth := physical_ten_three_fifth_ports u L hu hcU0 hcV0 hP
  have hUpper := physical_nine_ancestor_sixth_upper
    (columnSum e J) (columnSum a K) u J K L
    (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ ha)
    hHistory hSelected.2.1 hJ6 hFifth.2.1 hSUpper
  have hWL : W = L := hPrevious.1.1.1.1
  have hW7 : 7 ≤ W := by
    rw [hWL]
    exact hL7
  have hW6 : 6 ≤ W := Nat.le_trans (by decide : 6 ≤ 7) hW7
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 7) hW7
  have h5W : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW7
  have h6W : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW7
  have hIterU : iterPairs u L 3 = (L, nextColumns r L) := by
    simp only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true]
    rfl
  have hMapG5 : nextColumns r L 5 = columnSum g W 5 := by
    have hm := hPrevious.1.1.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at hm
    simpa only [hIterU] using hm
  have hMapG6 : nextColumns r L 6 = columnSum g W 6 := by
    have hm := hPrevious.1.1.1.2.1 6 h6W
    change (iterPairs u L 3).2 6 = columnSum g W 6 at hm
    simpa only [hIterU] using hm
  have hG2 : columnSum g W 2 = 9 := hPrevious.2.2
  have hT3 : 3 ≤ T := Nat.le_trans (by decide : 3 ≤ 8) hT
  have hFlags := actual196_later_nongrowth_flags T W g hT3 hg hcG hlater
  let rawG := columnSum g W
  let rawE := nextColumns rawG W
  let rawB := nextColumns rawE (W + 1)
  let rawD := nextColumns rawB (W + 1)
  have hGMode : carry rawG W = 1 := hcG
  have hERaw : carry (nextColumns rawG W) (W + 1) = 0 := hFlags.1
  have hBRaw : carry (nextColumns (nextColumns rawG W) (W + 1)) (W + 1) = 0 :=
    hFlags.2.1
  have hIterD : iterPairs rawG W 3 = (W + 1, rawD) := by
    simp only [iterPairs, nextWidth, hGMode, Nat.one_ne_zero,
      if_false, hERaw, hBRaw, if_true]
    rfl
  have hZW : Z = W + 1 := hPrevious.2.1.2.1
  have h4Z : 4 < Z := by
    rw [hZW]
    exact Nat.lt_of_lt_of_le h4W (Nat.le_succ W)
  have hMapD4 : rawD 4 = columnSum d Z 4 := by
    have hm := hPrevious.2.1.2.2.1 4 h4Z
    change (iterPairs rawG W 3).2 4 = columnSum d Z 4 at hm
    simpa only [hIterD] using hm
  have hD4Raw : rawD 4 ≤ 9 := by
    simpa only [hMapD4] using hLow4
  obtain ⟨_hGB4, _hGL5, _hE4, _hEL4, _hBL4, _hEB5, _hBB5,
    _hE5, _hEB6, hG5Terminal⟩ :=
    physical_ten_three_sixth_terminal_ports rawG W
      (canonical_admissible _ _ _ hg) hW6 hG2 hG10 hG4 hGMode hERaw hBRaw hD4Raw
  have hG5RawCases : nextColumns r L 5 = 6 ∨ nextColumns r L 5 = 15 := by
    simpa only [hMapG5] using hG5Terminal
  have hSixth := physical_ten_three_sixth_ports u L hu hL6 hcU0 hcV0 hcR0 hP
    hUpper.2.2 hG5RawCases
  obtain ⟨hU5, _hV5, _hR5, _hUB6, _hVB6, _hRB6, hG5Raw⟩ := hSixth.2
  have hLowerPorts := physical_nine_fifteen_ancestor_seventh_lower
    (columnSum e J) (columnSum a K) u J K L
    (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ ha)
    hHistory hSelected.2.1 hJ7 hFifth.2.1 hU5 hSUpper
  obtain ⟨_hSavedHistory, _hSavedAncestor, _hQ4, _hS4, _hQ5,
    _hQB5, _hQL6, hLower⟩ := hLowerPorts
  have hSeventh := physical_ten_three_seventh_small u L hu hL7 hcU0 hcV0 hcR0
    hSixth hLower
  have hG5Actual : rawG 5 = 6 := hMapG5.symm.trans hG5Raw
  have hG6Actual : rawG 6 ≤ 1 := by
    simpa only [hMapG6] using hSeventh.2
  exact physical_ten_three_small_seventh_impossible rawG W
    (canonical_admissible _ _ _ hg) hW7 hG2 hG10 hG4 hG5Actual hG6Actual
    hGMode hERaw hBRaw hD4Raw

#print axioms actual196000_terminal100_ten_three_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100TenThreeExcluded
