import P196.Direct196Nongrowth.Earlier000Terminal100TenSixExcluded
import P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction
import P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original23 parent, including its G4=4 and G4=6 exclusions.
For G3=10,G4=12 the existing global low D4 forces G5=6 or15.
On the SAME U/Q ancestor rows that forces U5=17 and reverseU6=1,
whereas the retained ancestor equality17 window gives reverseU6=0.
No new actual premise, clock shift, or independently chosen witness is used. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenTwelveExcluded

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

theorem actual196000_terminal100_ten_twelve_excluded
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
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 12) := by
  have hOld := actual196000_terminal100_ten_six_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG10 hG4
  have hBase := hOld.1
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
  have hP : TenElevenFifthResult u L 10 12 := by
    simpa only [hG10, hG4] using hSelected.1
  have hFifth := physical_ten_twelve_fifth_ports u L hu hcU0 hcV0 hP
  have hU4 : u 4 = 10 := hFifth.2.1
  have hWindow := physical_ten_ancestor_sixth_window
    (columnSum e J) (columnSum a K) u J K L
    (canonical_admissible _ _ _ ha) hu hHistory hSelected.2.1 hK6 hU4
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
  obtain ⟨_hGB4, _hGL5, _hE4, _hEL4, _hBL4,
    _hEB5, _hBB5, _hE5, _hEB6, hG5⟩ :=
    physical_ten_twelve_sixth_terminal_ports rawG W
      (canonical_admissible _ _ _ hg) hW6 hG2 hG10 hG4 hGMode hERaw hBRaw hD4Raw
  have hRawG5 : nextColumns r L 5 = 6 ∨ nextColumns r L 5 = 15 := by
    rw [hMapG5]
    exact hG5
  have hSixth := physical_ten_twelve_sixth_low_ports
    u L hu hL6 hcU0 hcV0 hcR0 hP hWindow.2.2.1 hRawG5
  obtain ⟨_hU4Again, hU5, _hV5, _hR5, _hG5Six, hUB6, _hVB6, _hRB6⟩ := hSixth.2
  have hZero : carry u (L - 6) = 0 := hWindow.2.2.2 hU5
  exact Nat.zero_ne_one (hZero.symm.trans hUB6)

#print axioms actual196000_terminal100_ten_twelve_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100TenTwelveExcluded
