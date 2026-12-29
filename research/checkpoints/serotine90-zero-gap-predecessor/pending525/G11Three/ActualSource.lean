import P196.Direct196Nongrowth.Earlier000Terminal100ElevenTwoExcluded
import P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original23 G4=2 exclusion result literally. The SAME
ancestor U4=12 -> U5>=8 implication forces G5=9 in the G4=3 case.
Original global all-low supplies D5/D6. No new premise or witness is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100ElevenThreeExcluded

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

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenTerminalFifth
open P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100ElevenTwoExcluded
open P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_eleven_three_excluded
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
    (    (    (((    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
    (columnSum g W 3 = 11 →
      ElevenTerminalPorts (columnSum g W) (columnSum d Z) W)) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 11 →
      ElevenGlobalFifthResult (columnSum g W) (columnSum d Z) W)) ∧
    (columnSum g W 3 = 11 →
      (columnSum p L 4 = 12 → 8 ≤ columnSum p L 5) ∧
      columnSum g W 4 ≠ 2)) ∧
    (columnSum g W 3 = 11 → columnSum g W 4 ≠ 3) := by
  have hOld := actual196000_terminal100_eleven_two_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hEleven hThree
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inr hEleven
  obtain ⟨a, K, e, J, b, H, hWitness, hIncoming⟩ := hOld.1.1.1.2
  have hTen := (hWitness.2 hCase).1
  have hL10 : 10 ≤ L := (hIncoming hCase).2.1.2.2.2
  have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hL10
  have hL6 : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 7) hL7
  have hTenThree : TenElevenFifthResult (columnSum p L) L 11 3 := by
    simpa only [hEleven, hThree] using hTen
  have hu : Admissible L (columnSum p L) := canonical_admissible _ _ _ hp
  obtain ⟨_hF, _hU4, _hU5, _hV5, _hR5, _hBackU6, _hBackV6,
    _hBackR6, hRawNine⟩ := physical_eleven_three_sixth
      (columnSum p L) L hu hL6 hcU hcV hcR hTenThree (hOld.2 hEleven).1
  have hPrevious := hOld.1.1.2.1.1.1
  have hParents := hPrevious.1.1
  have hWL : W = L := hParents.1.1
  have hW7 : 7 ≤ W := by simpa only [hWL] using hL7
  have h5W : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW7
  have h6W : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW7
  let u := columnSum p L
  let rawG := nextColumns (nextColumns (nextColumns u L) L) L
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry (nextColumns u L) L = 0 := hcV
  have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hMapG5 : rawG 5 = columnSum g W 5 := by
    have hm := hParents.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at hm
    simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using hm
  have hG5 : columnSum g W 5 = 9 := hMapG5.symm.trans hRawNine
  have hZW : Z = W + 1 := hPrevious.2.1.2.1
  have h5Z : 5 < Z := by
    rw [hZW]
    exact Nat.lt_trans h5W (Nat.lt_succ_self W)
  have h6Z : 6 < Z := by
    rw [hZW]
    exact Nat.lt_trans h6W (Nat.lt_succ_self W)
  have hT3 : 3 ≤ T := Nat.le_trans (by decide : 3 ≤ 8) hT
  have hFlags := actual196_later_nongrowth_flags T W g hT3 hg hcG hlater
  let q := columnSum g W
  let terminalE := nextColumns q W
  let terminalB := nextColumns terminalE (W + 1)
  let rawD := nextColumns terminalB (W + 1)
  have hQGrow : carry q W = 1 := hcG
  have hERaw : carry (nextColumns q W) (W + 1) = 0 := hFlags.1
  have hBRaw : carry (nextColumns (nextColumns q W) (W + 1)) (W + 1) = 0 :=
    hFlags.2.1
  have hIter : iterPairs q W 3 = (W + 1, rawD) := by
    simp only [iterPairs, nextWidth, hQGrow, Nat.one_ne_zero,
      if_false, hERaw, hBRaw, if_true]
    rfl
  have hMapD : ∀ i, i < Z → rawD i = columnSum d Z i := by
    intro i hi
    have hm := hPrevious.2.1.2.2.1 i hi
    change (iterPairs q W 3).2 i = columnSum d Z i at hm
    simpa only [hIter] using hm
  exact terminal_eleven_three_sixth_impossible
    (columnSum g W) (columnSum d Z) W (canonical_admissible _ _ _ hg)
    hW7 hcG hERaw hBRaw (hOld.1.2.2.2.2 hEleven) hThree hG5
    (hMapD 5 h5Z) (hMapD 6 h6Z)
    (hOld.1.2.2.1 5 h5Z) (hOld.1.2.2.1 6 h6Z)

#print axioms actual196000_terminal100_eleven_three_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100ElevenThreeExcluded
