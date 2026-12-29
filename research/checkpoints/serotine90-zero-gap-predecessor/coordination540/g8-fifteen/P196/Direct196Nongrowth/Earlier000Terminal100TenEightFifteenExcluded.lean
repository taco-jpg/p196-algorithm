import P196.Direct196Nongrowth.Earlier000Terminal100TenEightSixSevenExcluded
import P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Retain the entire original23 six/seven exclusion and the SAME selected ancestry.
The existing Q->U growth balance and three reverse carries exclude only
the remaining G8 next output15. The original seven-case result then leaves
1, 8, 9, 10, with no new actual coordinate hypothesis. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenEightFifteenExcluded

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
open P196.Direct196Nongrowth.Earlier000Terminal100TenThreeExcluded
open P196.Direct196Nongrowth.TerminalTenBadFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenBadFifthExcluded
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

open P196.Direct196Nongrowth.Earlier000Terminal100TenEightProfiles
open P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical

open P196.Direct196Nongrowth.Earlier000Terminal100TenEightSixSevenExcluded
open P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical

private theorem remaining_four_cases
    (g e b d a t x y : Nat)
    (hCases : TenEightSixthCases g e b d a t x y)
    (h6 : g ≠ 6) (h7 : g ≠ 7) (h15 : g ≠ 15) :
    g = 1 ∨ g = 8 ∨ g = 9 ∨ g = 10 := by
  rcases hCases with h | h | h | h | h | h | h
  · exact Or.inl h.1
  · exact False.elim (h6 h.1)
  · exact False.elim (h7 h.1)
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr h.1))
  · exact False.elim (h15 h.1)

theorem actual196000_terminal100_ten_eight_fifteen_excluded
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
    (
    ((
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
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 3)) ∧
    (columnSum g W 3 = 10 →
      TenOrdinaryFourth (columnSum g W) W ∧
      columnSum g W 4 ≠ 2 ∧ columnSum g W 4 ≠ 7 ∧
      columnSum g W 4 ≠ 11 ∧ columnSum g W 4 ≠ 16)
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 8 →
      TenEightUpstream (columnSum p L) L ∧
      TenEightTerminalResult (columnSum g W) W ∧
      columnSum d Z 4 = 9 ∧
      (let rawE := nextColumns (columnSum g W) W
       let rawB := nextColumns rawE (W + 1)
       TenEightSixthCases (columnSum g W 5) (rawE 5) (rawB 5) (columnSum d Z 5)
         (carry (columnSum g W) (W - 5)) (carry (columnSum g W) (W - 6))
         (carry rawE ((W + 1) - 6)) (carry rawB ((W + 1) - 6))))
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 8 →
      columnSum g W 5 ≠ 6 ∧ columnSum g W 5 ≠ 7)
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 8 →
      columnSum g W 5 ≠ 15 ∧
      (columnSum g W 5 = 1 ∨ columnSum g W 5 = 8 ∨
        columnSum g W 5 = 9 ∨ columnSum g W 5 = 10)) := by
  have hOld := actual196000_terminal100_ten_eight_six_seven_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG10 hG8
  have hG8Parent := hOld.1
  have hProfiles := hG8Parent.2 hG10 hG8
  have hPrior := hG8Parent.1
  have hBase := hPrior.1.1.1.1.1
  have hStrong := hBase.1
  have hTerminal := hBase.2.1
  have hPrevious : TerminalThirdNineContract T L W Z p g d := hTerminal.1.1
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hEight : TenEightUpstream u L := hProfiles.1
  obtain ⟨a, K, e, J, _ancestorB, _H, hSame, hGrow⟩ := hStrong.2
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inl hG10
  have hSelected := hSame.2 hCase
  obtain ⟨_hSRange, hWidths, _hBPorts, _hB4, _hSLower, _hSUpper⟩ := hGrow hCase
  obtain ⟨ha, _he, _hb, hHistory, _hProfile, _hAge, _hH6, _hJH,
    _hIncoming, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hSame.1.1
  have hAncestor : TenElevenAncestorFifth (columnSum e J) (columnSum a K) u J K :=
    hSelected.2.1
  have hK7 : 7 ≤ K := Nat.le_trans (by decide : 7 ≤ 9) hWidths.2.2.1
  have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hWidths.2.2.2
  have hWL : W = L := hPrevious.1.1.1.1
  have hW7 : 7 ≤ W := by
    rw [hWL]
    exact hL7
  have h5W : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW7
  have hIterU : iterPairs u L 3 = (L, nextColumns r L) := by
    simp only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] <;> rfl
  have hMapG5 : nextColumns r L 5 = columnSum g W 5 := by
    have hm := hPrevious.1.1.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at hm
    simpa only [hIterU] using hm
  have hNot15 : columnSum g W 5 ≠ 15 := by
    intro h15
    have hRaw15 : nextColumns r L 5 = 15 := hMapG5.trans h15
    exact physical_ten_eight_fifteen_impossible
      (columnSum e J) (columnSum a K) u J K L
      (canonical_admissible _ _ _ ha) hu hK7 hHistory hAncestor
      hcU0 hcV0 hcR0 hEight hRaw15
  have hOldCuts := hOld.2 hG10 hG8
  let rawE := nextColumns (columnSum g W) W
  let rawB := nextColumns rawE (W + 1)
  have hCases : TenEightSixthCases
      (columnSum g W 5) (rawE 5) (rawB 5) (columnSum d Z 5)
      (carry (columnSum g W) (W - 5)) (carry (columnSum g W) (W - 6))
      (carry rawE ((W + 1) - 6)) (carry rawB ((W + 1) - 6)) :=
    hProfiles.2.2.2
  exact ⟨hNot15, remaining_four_cases _ _ _ _ _ _ _ _
    hCases hOldCuts.1 hOldCuts.2 hNot15⟩

#print axioms actual196000_terminal100_ten_eight_fifteen_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100TenEightFifteenExcluded
