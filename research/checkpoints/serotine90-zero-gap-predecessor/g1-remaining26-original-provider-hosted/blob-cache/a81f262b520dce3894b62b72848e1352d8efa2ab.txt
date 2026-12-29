import P196.Direct196Nongrowth.Earlier000Terminal100TenTwelveExcluded
import P196.Direct196Nongrowth.Earlier000TenFourthFifteenObstruction
import P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original23 G4=12 parent.
G3=10,G4=15 forces G5=18 on the SAME U/Q ancestor rows, while the
already inherited global low D4 contradicts the SAME terminal E5=15.
No actual hypothesis, row, clock, or independently chosen carry is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenFifteenExcluded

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

theorem actual196000_terminal100_ten_fifteen_excluded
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
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 15) := by
  have hOld := actual196000_terminal100_ten_twelve_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG10 hG4
  have hBase := hOld.1.1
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
  obtain ⟨_hSRange, hWidths, _hBPorts, _hB4, _hSLower, _hSUpper⟩ := hGrow hCase
  obtain ⟨ha, _he, _hb, hHistory, _hProfile, _hAge, _hH6, _hJH,
    _hIncoming, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hSame.1.1
  have hK6 : 6 ≤ K := Nat.le_trans (by decide : 6 ≤ 9) hWidths.2.2.1
  have hL6 : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 10) hWidths.2.2.2
  have hP : TenElevenFifthResult u L 10 15 := by
    simpa only [hG10, hG4] using hSelected.1
  have hFifth := physical_ten_fifteen_fifth_ports u L hu hcU0 hcV0 hP
  have hLower := physical_eleven_ancestor_sixth_lower
    (columnSum e J) (columnSum a K) u J K L
    (canonical_admissible _ _ _ ha) hHistory hSelected.2.1 hK6 hFifth.2.1
  have hSixth := physical_ten_fifteen_sixth_nines
    u L hu hL6 hcU0 hcV0 hcR0 hP hLower.2.2
  obtain ⟨_hSavedSixth, _hU5, _hV5, _hR5, _hUB6, _hVB6, _hRB6, hG5Raw⟩ := hSixth
  have hWL : W = L := hPrevious.1.1.1.1
  have hW6 : 6 ≤ W := by
    rw [hWL]
    exact hL6
  have h5W : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 6) hW6
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 6) hW6
  have hIterU : iterPairs u L 3 = (L, nextColumns r L) := by
    simp only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true]
    rfl
  have hMapG5 : nextColumns r L 5 = columnSum g W 5 := by
    have hm := hPrevious.1.1.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at hm
    simpa only [hIterU] using hm
  have hG5Actual : columnSum g W 5 = 18 := hMapG5.symm.trans hG5Raw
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
  exact physical_ten_fifteen_eighteen_terminal_impossible rawG W
    (canonical_admissible _ _ _ hg) hW6 hG2 hG10 hG4 hG5Actual
    hGMode hERaw hBRaw hD4Raw

#print axioms actual196000_terminal100_ten_fifteen_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100TenFifteenExcluded
