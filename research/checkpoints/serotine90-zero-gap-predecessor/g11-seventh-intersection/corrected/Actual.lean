import P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhTerminal
import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Preserve the complete original23 terminal-and-ancestor result.
Intersect its SAME canonical U/V/R/G column6 and reflected column7
ports, retaining both G5 branches and the original whole-row maps. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhFlat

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
open P196.Direct196Nongrowth.Earlier000Terminal100ElevenThreeExcluded
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSixth
open P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSevenTwoExcluded
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhAncestors
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal
open P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhTerminal
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem ancestor_input_ranges
    (s q u : Nat → Nat) (J K g5 : Nat)
    (h : ElevenElevenSeventhAncestorCases s q u J K g5) :
    (g5 = 7 → u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) ∧
    (g5 = 16 → u 6 = 7 ∨ u 6 = 8 ∨ u 6 = 9) := by
  rcases h with ⟨hSeven, h⟩ | ⟨hSixteen, h⟩
  · constructor
    · intro _hSeven
      rcases h with h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    · intro hBad
      exact ((by decide : (7 : Nat) ≠ 16) (hSeven.symm.trans hBad)).elim
  · constructor
    · intro hBad
      exact ((by decide : (16 : Nat) ≠ 7) (hSixteen.symm.trans hBad)).elim
    · intro _hSixteen
      rcases h with h | h | h | h
      · exact Or.inl h.1
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)

private theorem terminal_output_ranges
    (g : Nat → Nat) (N d6 : Nat)
    (h : ElevenElevenTerminalSeventhResult g N d6) :
    (g 5 = 7 → g 6 = 2 ∨ g 6 = 7 ∨ g 6 = 8 ∨ g 6 = 9 ∨
      g 6 = 11 ∨ g 6 = 16 ∨ g 6 = 17 ∨ g 6 = 18) ∧
    (g 5 = 16 → g 6 = 2 ∨ g 6 = 7 ∨ g 6 = 8 ∨ g 6 = 11 ∨
      g 6 = 16 ∨ g 6 = 17 ∨ g 6 = 18) := by
  constructor
  · intro hSeven
    rcases h.2.2.1 hSeven with h | h | h | h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.1)))))))
  · intro hSixteen
    rcases h.2.2.2 hSixteen with h | h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.1))))))

theorem actual196000_terminal100_eleven_eleven_seventh_flat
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
    (    (    ((    (    (((    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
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
    (columnSum g W 3 = 11 → columnSum g W 4 ≠ 3)) ∧
    (∃ a K e J b H,
      (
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
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
       ElevenElevenTerminalSixth (columnSum g W) W ∧
       (let u := columnSum p L
         let v := nextColumns u L
         let r := nextColumns v L
         TenElevenFifthResult u L 11 11 ∧
         u 4 = 13 ∧ v 4 = 7 ∧ r 4 = 15 ∧
         carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
         ElevenElevenSixthCases u L (columnSum g W 5)) ∧
       ElevenElevenAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K L))) ∧
    (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
      columnSum g W 5 = 7 → columnSum g W 6 ≠ 2)) ∧
    (∃ a K e J b H,
      (
      (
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
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
       ElevenElevenTerminalSixth (columnSum g W) W ∧
       (let u := columnSum p L
         let v := nextColumns u L
         let r := nextColumns v L
         TenElevenFifthResult u L 11 11 ∧
         u 4 = 13 ∧ v 4 = 7 ∧ r 4 = 15 ∧
         carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
         ElevenElevenSixthCases u L (columnSum g W 5)) ∧
       ElevenElevenAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K L)) ∧
      (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
       columnSum b H 5 = 2 + 9 * carry (columnSum b H) (H - 5) ∧
       carry (columnSum b H) 6 = carry (columnSum b H) (H - 5) ∧
       (1 ≤ columnSum e J 6 ∧ columnSum e J 6 ≤ 12) ∧
       ElevenElevenSeventhAncestorCases (columnSum e J) (columnSum a K)
         (columnSum p L) J K (columnSum g W 5)))) ∧
    (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
      ElevenElevenTerminalSeventhResult (columnSum g W) W (columnSum d Z 6))
    ) ∧
    (columnSum g W 3 = 11 → columnSum g W 4 = 11 →
      ElevenElevenSeventhFlatResult (columnSum p L) L
        (columnSum g W 5) (columnSum g W 6)) := by
  have hOld := actual196000_terminal100_eleven_eleven_seventh_terminal
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hEleven hG4
  have hAncestorOld := hOld.1
  have hSixthOld := hAncestorOld.1.1
  have hGlobal := hSixthOld.1.1.1
  have hPrevious := hGlobal.1.2.1.1.1
  have hParents := hPrevious.1.1
  have hWL : W = L := hParents.1.1
  obtain ⟨a, K, e, J, _b, _H, hSame, hAdvance⟩ := hAncestorOld.2
  have hIncoming := hSame.1.2 (Or.inr hEleven)
  have hL10 : 10 ≤ L := hIncoming.2.1.2.2.2
  have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hL10
  have hW7 : 7 ≤ W := by simpa only [hWL] using hL7
  have h6W : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW7
  have hChosen := hSame.2 hEleven hG4
  obtain ⟨_hF, _hU4, _hV4, _hR4, _hBackU5, _hBackV5, _hBackR5, hSixth⟩ :=
    hChosen.2.1
  have hAncestorCases := (hAdvance hEleven hG4).2.2.2
  have hU6 := ancestor_input_ranges
    (columnSum e J) (columnSum a K) (columnSum p L) J K (columnSum g W 5)
    hAncestorCases
  have hG6 := terminal_output_ranges (columnSum g W) W (columnSum d Z 6)
    (hOld.2 hEleven hG4)
  let u := columnSum p L
  let rawG := nextColumns (nextColumns (nextColumns u L) L) L
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry (nextColumns u L) L = 0 := hcV
  have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hMapG6 : rawG 6 = columnSum g W 6 := by
    have hm := hParents.1.2.1 6 h6W
    change (iterPairs u L 3).2 6 = columnSum g W 6 at hm
    simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using hm
  have hNotTwo : columnSum g W 5 = 7 → columnSum g W 6 ≠ 2 :=
    hAncestorOld.1.2 hEleven hG4
  exact physical_eleven_eleven_seventh_flat_intersection
    (columnSum p L) L (columnSum g W 5) (columnSum g W 6)
    (canonical_admissible _ _ _ hp) hL7 hcU hcV hcR hSixth hU6 hG6 hMapG6 hNotTwo

#print axioms actual196000_terminal100_eleven_eleven_seventh_flat
end P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhFlat
