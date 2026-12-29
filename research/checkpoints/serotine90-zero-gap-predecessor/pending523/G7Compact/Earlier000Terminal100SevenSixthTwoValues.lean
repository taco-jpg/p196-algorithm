import P196.Direct196Nongrowth.Earlier000Terminal100SevenSevenSixthExcluded
import P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates

/-! SOURCE_ONLY_UNCOMPILED.
The complete original23 G7 parent is retained. Its SAME U5=4 and U5=7
exclusions combine with the original flat sixth-column state to leave U5=5 or6.
No actual input, terminal bound, witness or clock is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SevenSixthTwoValues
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
open P196.Direct196Nongrowth.Earlier000Terminal100SevenSevenSixthExcluded
open P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_seven_sixth_two_values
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
    (columnSum g W 3 = 7 → columnSum p L 5 ≠ 7)) ∧
    (columnSum g W 3 = 7 → columnSum p L 5 = 5 ∨ columnSum p L 5 = 6) := by
  have hOld := actual196000_terminal100_seven_seven_sixth_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG7
  have hGlobalOld := hOld.1.1
  have hSevenOriginal := hGlobalOld.1.1
  have hTerminal := hSevenOriginal.2.1
  have hPrior := hTerminal.1.1
  have hL5 : 5 ≤ L := hPrior.1.2.1
  have hGlobalCase : SevenGlobalFifthResult p g d L W Z :=
    hGlobalOld.2.2.2.2 hG7
  obtain ⟨_hG4, hU4, hV4, _hR4, hUBack5, hVBack5, hRBack5, _hRest⟩ :=
    hGlobalCase
  let u := columnSum p L
  let v := nextColumns u L
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hUFlat, if_true] using admissible_next u L hu
  have h4 : 4 < L := by omega
  have hLNotFive : L ≠ 5 := by
    intro hLFive
    have hReflect : L - 1 - 4 = 0 := by omega
    have hSym := hu.2.2.2.1 4 h4
    rw [hReflect] at hSym
    have hFalse : (3 : Nat) = 1 := hU4.symm.trans (hSym.trans hu0)
    cases hFalse
  have hL6 : 6 ≤ L := by omega
  have hULow4Bit := carry_bounded u L hu.2.2.1 4 (by omega)
  have hVLow4Bit := carry_bounded v L hv.2.2.1 4 (by omega)
  have hULow5 : carry u 5 = 0 := by
    change (u 4 + carry u 4) / 10 = 0
    rw [hU4]
    omega
  have hVLow5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hV4]
    omega
  have hCandidates := physical_flat_sixth_four_candidates u L hu hL6
    hUFlat hVFlat hULow5 hVLow5 hUBack5 hVBack5 hRBack5
  have hNotFour : u 5 ≠ 4 := hOld.1.2 hG7
  have hNotSeven : u 5 ≠ 7 := hOld.2 hG7
  rcases hCandidates with hFour | hFive | hSix | hSeven
  · exact False.elim (hNotFour hFour)
  · exact Or.inl hFive
  · exact Or.inr hSix
  · exact False.elim (hNotSeven hSeven)

#print axioms actual196000_terminal100_seven_sixth_two_values
end P196.Direct196Nongrowth.Earlier000Terminal100SevenSixthTwoValues
