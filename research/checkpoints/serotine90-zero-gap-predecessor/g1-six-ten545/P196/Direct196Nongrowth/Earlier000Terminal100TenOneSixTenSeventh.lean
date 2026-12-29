import P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixNext
import P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh
import P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical

/-! SOURCE_ONLY_UNCOMPILED. Entire original23 parent retained.
G5=6,G6=10 forces U7/V7/R7=9/9/0 and G7=0/1 using the SAME Q predecessor.
No caller hypothesis or replacement witness is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixTenSeventh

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
open P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical
open P196.Direct196Nongrowth.Earlier000Terminal100TenBadFifthExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneAncestorSixth
open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
open P196.Direct196Nongrowth.TerminalTenOneFifthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneFifth
open P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

open P196.Direct196Nongrowth.Earlier000Terminal100TenOneTwelveExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneThreeFour

open P196.Direct196Nongrowth.Earlier000Terminal100TenOneFiveCases
open P196.Direct196Nongrowth.Earlier000TenOneTenSixth
open P196.Direct196Nongrowth.TerminalTenOneTenSixth

open P196.Direct196Nongrowth.Earlier000Terminal100TenOneTenExcluded
open P196.Direct196Nongrowth.TerminalTenOneSixSeventh
open P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical


open P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixNext
open P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical

theorem actual196000_terminal100_ten_one_six_ten_seventh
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
      columnSum g W 4 ≠ 11 ∧ columnSum g W 4 ≠ 16)) ∧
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
    (∃ a K e J b H,
      ((      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
        columnSum a K 4 = 6 ∧ columnSum e J 4 = 12 ∧
        carry (columnSum a K) (K - 4) = 0 ∧
        carry (columnSum e J) (J - 5) = 1 ∧
        carry (columnSum a K) 5 = 0 ∧
        carry (columnSum a K) (K - 5) = 0 ∧ carry (columnSum a K) 6 = 0 ∧
        ((columnSum p L 5 = 9 ∧ columnSum a K 5 = 3 ∧
          columnSum e J 5 = 11 ∧ carry (columnSum e J) (J - 6) = 0) ∨
         (columnSum p L 5 = 10 ∧ columnSum a K 5 = 4 ∧
          columnSum e J 5 = 11 ∧ carry (columnSum e J) (J - 6) = 1) ∨
         (columnSum p L 5 = 11 ∧ columnSum a K 5 = 5 ∧
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0))))) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      TenOneTerminalFifth (columnSum g W) W ∧
      TenOneMatchedFifth (columnSum p L) L (columnSum g W 5)
        (nextColumns (columnSum g W) W 5))) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum p L 5 ≠ 11 ∧
      (columnSum p L 5 = 9 ∨ columnSum p L 5 = 10) ∧
      (columnSum g W 5 = 0 ∨ columnSum g W 5 = 1 ∨ columnSum g W 5 = 3 ∨
       columnSum g W 5 = 4 ∨ columnSum g W 5 = 5 ∨ columnSum g W 5 = 6 ∨
       columnSum g W 5 = 10))) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 ≠ 3 ∧ columnSum g W 5 ≠ 4 ∧
      (columnSum g W 5 = 0 ∨ columnSum g W 5 = 1 ∨
       columnSum g W 5 = 5 ∨ columnSum g W 5 = 6 ∨ columnSum g W 5 = 10)) ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 ≠ 10 ∧
      (columnSum g W 5 = 0 ∨ columnSum g W 5 = 1 ∨
       columnSum g W 5 = 5 ∨ columnSum g W 5 = 6))
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 → columnSum g W 5 = 6 →
      let u := columnSum p L
      let v := nextColumns u L
      let r := nextColumns v L
      let rawG := columnSum g W
      let e := nextColumns rawG W
      let b := nextColumns e (W + 1)
      let rawD := nextColumns b (W + 1)
      carry e ((W + 1) - 6) = 0 ∧
      ((rawG 6 = 0 ∧ e 6 = 6 ∧ b 6 = 12 + carry e ((W + 1) - 7) ∧
        rawD 6 = 5 + 2 * carry e ((W + 1) - 7) + carry b ((W + 1) - 7)) ∨
       ((rawG 6 = 1 ∨ rawG 6 = 10) ∧ e 6 = 7 ∧
        carry e ((W + 1) - 7) = 0 ∧ carry b ((W + 1) - 7) = 0 ∧
        b 6 = 14 ∧ rawD 6 = 9)) ∧
      (((rawG 6 = 0 ∨ rawG 6 = 1) ∧ u 6 = 4 ∧ v 6 = 10 ∧ r 6 = 0 ∧
        carry u (L - 7) = 1 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = rawG 6) ∨
       (rawG 6 = 10 ∧ u 6 = 5 ∧ v 6 = 12 ∧ r 6 = 5 ∧
        carry u (L - 7) = 1 ∧ carry v (L - 7) = 1 ∧ carry r (L - 7) = 0)))
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 → columnSum g W 6 = 10 →
      let u := columnSum p L
      let v := nextColumns u L
      let r := nextColumns v L
      u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 0 ∧
      carry u (L - 8) = 1 ∧ carry v (L - 8) = 1 ∧
      (columnSum g W 7 = 0 ∨ columnSum g W 7 = 1) ∧
      carry r (L - 8) = columnSum g W 7) := by
  have hOld := actual196000_terminal100_ten_one_six_next
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal
  refine ⟨hOld, ?_⟩
  intro hG10 hGOne hG5 hG6
  have hPrior := hOld.1
  have hFifth := hPrior.1.1.1
  have hAncestor := hFifth.2.1
  have hCurrent := hFifth.2.2 hG10 hGOne
  have hSix := hOld.2 hG10 hGOne hG5
  have hBad := hFifth.1
  have hBase := hBad.1.1.1.1.1
  have hTerminal := hBase.2.1
  have hPrevious : TerminalThirdNineContract T L W Z p g d := hTerminal.1.1
  obtain ⟨a, K, _e, _J, _b, _H, hSame, hOne⟩ := hAncestor.2
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inl hG10
  have hRefined := hSame.2 hCase
  obtain ⟨ha, _he, _hb, hHistory, _hProfile, _hAge, _hH6, _hJH,
    _hBGrow, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hSame.1.1.1
  let q := columnSum a K
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := columnSum g W
  have hq : Admissible K q := canonical_admissible _ _ _ ha
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hK8 : 8 ≤ K :=
    Nat.le_trans (by decide : 8 ≤ 9) hRefined.2.1.2.2.1
  have hL10 : 10 ≤ L := hRefined.2.1.2.2.2
  have hL8 : 8 ≤ L := Nat.le_trans (by decide : 8 ≤ 10) hL10
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS, _hWidthSQ,
    _hWholeSQ, hQ, _hS⟩ := hHistory
  have hQGrow : carry q K = 1 := hQ.1
  have hMapQTyped : ∀ i, i < L → nextColumns q K i = u i := hMapQ
  obtain ⟨_hQ4, _hS4, _hQB4, _hSB5, _hQL5, hQB5, hQL6, hCases⟩ :=
    hOne hG10 hGOne
  have hQB5Typed : carry q (K - 5) = 0 := hQB5
  have hQL6Typed : carry q 6 = 0 := hQL6
  have hRowsSix : OneMatchedFifthCases (u 5) (v 5) (r 5) 6
      (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6)) := by
    simpa only [hG5] using hCurrent.2.2.2
  have hU5 : u 5 = 10 := by
    unfold OneMatchedFifthCases at hRowsSix
    omega
  have hQ5 : q 5 = 4 := by
    rcases hCases with h9 | h10 | h11
    · have hWrong : u 5 = 9 := h9.1
      omega
    · exact h10.2.1
    · have hWrong : u 5 = 11 := h11.1
      omega
  have hPorts : u 6 = 5 ∧ v 6 = 12 ∧ r 6 = 5 ∧
      carry u (L - 7) = 1 ∧ carry v (L - 7) = 1 ∧ carry r (L - 7) = 0 := by
    rcases hSix.2.2 with hSmall | hTen
    · have hWrong : rawG 6 = 0 ∨ rawG 6 = 1 := hSmall.1
      change rawG 6 = 10 at hG6
      omega
    · exact hTen.2
  have hBounds := physical_four_five_growing_seventh q u K L
    hq hK8 hLK hQGrow hMapQTyped hQ5 hQL6Typed hQB5Typed hPorts.1
  have hResult := physical_six_ten_seventh_nines u L hu hL8 hcU0 hcV0 hcR0
    hPorts.1 hPorts.2.1 hPorts.2.2.1 hPorts.2.2.2.1
    hPorts.2.2.2.2.1 hPorts.2.2.2.2.2 hBounds.2.2.1
  have hWL : W = L := hPrevious.1.1.1.1
  have h7L : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 10) hL10
  have h7W : 7 < W := by simpa only [hWL] using h7L
  have hMapG7 : nextColumns r L 7 = rawG 7 := by
    have hm := hPrevious.1.1.1.2.1 7 h7W
    change (iterPairs u L 3).2 7 = columnSum g W 7 at hm
    simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using hm
  change u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 0 ∧
    carry u (L - 8) = 1 ∧ carry v (L - 8) = 1 ∧
    (nextColumns r L 7 = 0 ∨ nextColumns r L 7 = 1) ∧
    carry r (L - 8) = nextColumns r L 7 at hResult
  rw [hMapG7] at hResult
  exact hResult

#print axioms actual196000_terminal100_ten_one_six_ten_seventh
end P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixTenSeventh
