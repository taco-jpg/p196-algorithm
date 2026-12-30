import P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixEighthAncestors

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
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixTenSeventh
open P196.Direct196Nongrowth.Earlier000TenOneSixLowSeventh
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixOneExcluded
open P196.Direct196Nongrowth.Earlier000TenOneSixZeroAncestorSeventh
open P196.Direct196Nongrowth.Earlier000TenOneNineOlderSeventh
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000AncestorFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixForced
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixSeventhAncestors
open P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

example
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
    (((
    (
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
      carry r (L - 8) = columnSum g W 7)
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 → columnSum g W 5 = 6 →
      columnSum g W 6 ≠ 1 ∧ (columnSum g W 6 = 0 ∨ columnSum g W 6 = 10))
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 → columnSum g W 5 = 6 →
      columnSum g W 6 = 10)) ∧
    (∃ a K e J b H,
      (((      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0)))) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      SixTenAncestorSeventhPorts (columnSum e J) (columnSum a K) J K))) ∧
    (∃ a K e J b H,
      ((((      (      (Canonical (orbit 196 (T - 7)) a K ∧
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
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0)))) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      SixTenAncestorSeventhPorts (columnSum e J) (columnSum a K) J K)) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      SixTenAncestorEighthPorts (columnSum b H) (columnSum e J)
        (columnSum a K) (columnSum p L) H J K)) := by
  exact P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixEighthAncestors.actual196000_terminal100_ten_one_six_eighth_ancestors
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal

example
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
    (((
    (
    (
    (
    (
    (
    (
    (
    ((
    ((


    (
    ((    (    ((    (((    (((let u := columnSum p L
    W = L ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     u 1 = 6 ∧ u 2 = 4 ∧
     ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
       r 2 = 17 + carry v (L - 3) ∧
       columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
      (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
       r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧
     (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨
      columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨
      columnSum g W 2 = 17))) ∧
    (∃ d K e J,
      Canonical (orbit 196 (T - 7)) d K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1))) ∧
    (5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧
      (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17))) ∧
    ((3 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    columnSum g W 2 ≠ 3 ∧ columnSum g W 2 ≠ 8 ∧
    columnSum g W 2 ≠ 12 ∧ columnSum g W 2 ≠ 17) ∧
      (columnSum g W 2 = 9))) ∧
    (let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ (columnSum g W 3) ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ (columnSum g W 3) = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      let s := columnSum e J
      let q := columnSum a K
      let u := columnSum p L
      (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)))) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (    ∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
      (let u := columnSum p L
       let g3 := columnSum g W 3
       let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)))) ∧
    (∃ a K e J b H,
      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5)))) ∧
    (∃ a K e J b H,
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        (let b := columnSum b H
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (((    (((let u := columnSum p L
    W = L ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     u 1 = 6 ∧ u 2 = 4 ∧
     ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
       r 2 = 17 + carry v (L - 3) ∧
       columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
      (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
       r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧
     (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨
      columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨
      columnSum g W 2 = 17))) ∧
    (∃ d K e J,
      Canonical (orbit 196 (T - 7)) d K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1))) ∧
    (5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧
      (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17))) ∧
    ((3 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    columnSum g W 2 ≠ 3 ∧ columnSum g W 2 ≠ 8 ∧
    columnSum g W 2 ≠ 12 ∧ columnSum g W 2 ≠ 17) ∧
      (columnSum g W 2 = 9))) ∧
    (let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ (columnSum g W 3) ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ (columnSum g W 3) = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) ∧
    (let q := columnSum g W
    let e := nextColumns q W
    let b := nextColumns e (W + 1)
    carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
    let h := (g + x) / 10
    let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
    let p := (e + y) / 10
    let e2 := 9 - 9 * h
    let p2 := (e2 + p) / 10
    let b2 := 2 * e2 + p - 10 * p2
    let b := 2 * e + y - 10 * (e / 10 + p)
    let q := (b + z) / 10
    let q2 := (b2 + q) / 10
    let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
    let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
    (d2, d)) (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3)) ∧
    (let q := columnSum g W
     let r := columnSum d Z
     (q 3 = 4 ∨ q 3 = 5 ∨ q 3 = 6 ∨ q 3 = 7 ∨
      q 3 = 9 ∨ q 3 = 10 ∨ q 3 = 11 ∨ q 3 = 13 ∨
      q 3 = 14 ∨ q 3 = 15 ∨ q 3 = 16) ∧
    (r 2 = 0 ∨ r 2 = 1 ∨ r 2 = 9) ∧
    (r 2 = 9 ↔ carry q (W - 3) = 0) ∧
    (r 2 ≤ 1 ↔ carry q (W - 3) = 1))) ∧
    carry (columnSum d Z) Z = 0 ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 4)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 6)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 12)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 15)) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 ≠ 3)) ∧
    (columnSum g W 3 = 10 →
      (let e := nextColumns (columnSum g W) W
  let b := nextColumns e (W + 1)
  carry (columnSum g W) 4 = 1 ∧ carry (columnSum g W) (W - 3) = 1 ∧
  e 3 = carry (columnSum g W) 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) ∧
      columnSum g W 4 ≠ 2 ∧ columnSum g W 4 ≠ 7 ∧
      columnSum g W 4 ≠ 11 ∧ columnSum g W 4 ≠ 16)) ∧
    (
    ((    (    ((    (((    (((let u := columnSum p L
    W = L ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     u 1 = 6 ∧ u 2 = 4 ∧
     ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
       r 2 = 17 + carry v (L - 3) ∧
       columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
      (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
       r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧
     (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨
      columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨
      columnSum g W 2 = 17))) ∧
    (∃ d K e J,
      Canonical (orbit 196 (T - 7)) d K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1))) ∧
    (5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧
      (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17))) ∧
    ((3 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    columnSum g W 2 ≠ 3 ∧ columnSum g W 2 ≠ 8 ∧
    columnSum g W 2 ≠ 12 ∧ columnSum g W 2 ≠ 17) ∧
      (columnSum g W 2 = 9))) ∧
    (let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ (columnSum g W 3) ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ (columnSum g W 3) = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      let s := columnSum e J
      let q := columnSum a K
      let u := columnSum p L
      (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)))) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (    ∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
      (let u := columnSum p L
       let g3 := columnSum g W 3
       let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)))) ∧
    (∃ a K e J b H,
      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5)))) ∧
    (∃ a K e J b H,
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        (let b := columnSum b H
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        (let b := columnSum b H
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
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
      ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N) ∧
  carry g (N - 4) = 0 ∧ e 4 = 2 ∧ b 4 = 4 ∧
  carry e ((N + 1) - 5) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  d 4 = 8 + carry b ((N + 1) - 5) ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 1 + (g 5 + carry g (N - 6)) / 10 ∧
  0 = (e 5 + carry e ((N + 1) - 6)) / 10 ∧
  b 5 = e 5 % 10 + (e 5 + carry e ((N + 1) - 6)) % 10 ∧
  d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 ∧
  ((fun (g e : Nat) =>
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) (g 5) (e 5))) (columnSum g W) W) ∧
      ((fun (u : Nat → Nat) (L g5 e5 : Nat) =>
  (
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((fun (u : Nat → Nat) (L g3 g4 : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 1) ∧
    (u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11) ∧
    v 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    (u 5 + 1) / 10 = 1 ∧ v 5 / 10 = 0 ∧ r 5 / 10 = 0 ∧
    v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) ∧
    r 5 = 2 * v 5 + carry v (L - 6) ∧
    g 5 = 2 * r 5 + carry r (L - 6) ∧
    g 5 + 76 = 8 * u 5 + 4 * carry u (L - 6) +
      2 * carry v (L - 6) + carry r (L - 6) ∧ g 5 ≤ 18) ∧
  ((fun (g e : Nat) =>
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) g5 e5) ∧
  ((fun (u v r g x y z : Nat) =>
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 1 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
  (u = 9 ∧ v = 0 ∧ r = 1 ∧ g = 3 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 4 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 5 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 3 ∧ g = 6 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 10 ∧ v = 2 ∧ r = 5 ∧ g = 10 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 12 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 1)) (u 5) (nextColumns u L 5) (nextColumns (nextColumns u L) L 5) g5 (carry u (L - 6)) (carry (nextColumns u L) (L - 6)) (carry (nextColumns (nextColumns u L) L) (L - 6)))) (columnSum p L) L (columnSum g W 5) (nextColumns (columnSum g W) W 5)))) ∧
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
      carry r (L - 8) = columnSum g W 7)
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 → columnSum g W 5 = 6 →
      columnSum g W 6 ≠ 1 ∧ (columnSum g W 6 = 0 ∨ columnSum g W 6 = 10))
    ) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 → columnSum g W 5 = 6 →
      columnSum g W 6 = 10)) ∧
    (∃ a K e J b H,
      (((      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        (let b := columnSum b H
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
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
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0)))) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      ((columnSum a K) 6 = 1 + 9 * carry (columnSum a K) (K - 6) ∧
  carry (columnSum a K) 7 = carry (columnSum a K) (K - 6) ∧
  (columnSum a K) 7 = 8 + 9 * carry (columnSum a K) (K - 7) ∧
  carry (columnSum a K) 8 = carry (columnSum a K) (K - 7) ∧ carry (columnSum e J) 7 = 1 ∧
  (((columnSum e J) 6 = 10 ∧ (columnSum a K) 6 = 1 ∧ carry (columnSum e J) (J - 7) = 0 ∧
    (columnSum e J) 7 = 3 ∧ (columnSum a K) 7 = 8 ∧ carry (columnSum e J) (J - 8) = 1) ∨
  ((columnSum e J) 6 = 10 ∧ (columnSum a K) 6 = 1 ∧ carry (columnSum e J) (J - 7) = 0 ∧
    (columnSum e J) 7 = 8 ∧ (columnSum a K) 7 = 17 ∧ carry (columnSum e J) (J - 8) = 0) ∨
  ((columnSum e J) 6 = 14 ∧ (columnSum a K) 6 = 10 ∧ carry (columnSum e J) (J - 7) = 1 ∧
    (columnSum e J) 7 = 13 ∧ (columnSum a K) 7 = 8 ∧ carry (columnSum e J) (J - 8) = 1)))))) ∧
    (∃ a K e J b H,
      ((((      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
    (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (let u := columnSum p L
         let g3 := columnSum g W 3
         let g4 := columnSum g W 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
        (let s := columnSum e J
         let q := columnSum a K
         let u := columnSum p L
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x y z low : Nat) =>
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        (let b := columnSum b H
  nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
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
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0)))) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      ((columnSum a K) 6 = 1 + 9 * carry (columnSum a K) (K - 6) ∧
  carry (columnSum a K) 7 = carry (columnSum a K) (K - 6) ∧
  (columnSum a K) 7 = 8 + 9 * carry (columnSum a K) (K - 7) ∧
  carry (columnSum a K) 8 = carry (columnSum a K) (K - 7) ∧ carry (columnSum e J) 7 = 1 ∧
  (((columnSum e J) 6 = 10 ∧ (columnSum a K) 6 = 1 ∧ carry (columnSum e J) (J - 7) = 0 ∧
    (columnSum e J) 7 = 3 ∧ (columnSum a K) 7 = 8 ∧ carry (columnSum e J) (J - 8) = 1) ∨
  ((columnSum e J) 6 = 10 ∧ (columnSum a K) 6 = 1 ∧ carry (columnSum e J) (J - 7) = 0 ∧
    (columnSum e J) 7 = 8 ∧ (columnSum a K) 7 = 17 ∧ carry (columnSum e J) (J - 8) = 0) ∨
  ((columnSum e J) 6 = 14 ∧ (columnSum a K) 6 = 10 ∧ carry (columnSum e J) (J - 7) = 1 ∧
    (columnSum e J) 7 = 13 ∧ (columnSum a K) 7 = 8 ∧ carry (columnSum e J) (J - 8) = 1))))) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 = 6 →
      (fun (b s q u : Nat → Nat) (H J K : Nat) => 9 ≤ H ∧ b 5 = 8 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  ((s 7 = 3 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 2 1 ∧ s 8 ≤ 11 ∧
      (fun (a v w x y z : Nat) => (a = 9 ∧ v = 9 ∧ w = 17 + y ∧ x = 1 ∧ z = y) ∨
  (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 1 ∧ y = 0)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9))) ∨
   (s 7 = 8 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 2 6 ∧ 5 ≤ s 8 ∧ s 8 ≤ 16 ∧
      (fun (a v w x y : Nat) => (a = 7 ∧ v = 15 ∧ w = 14 ∧ x = 1 ∧ y = 1) ∨
  (a = 8 ∧ v = 16 ∧ w = 15 ∧ x = 0 ∧ y = 1) ∨
  (a = 8 ∧ v = 17 ∧ w = 16 ∧ x = 1 ∧ y = 1) ∨
  (a = 9 ∧ v = 18 ∧ w = 17 ∧ x = 0 ∧ y = 1)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8))) ∨
   (s 7 = 13 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 6 7 ∧ 6 ≤ s 8 ∧ s 8 ≤ 17 ∧
      (fun (a v w x y z : Nat) => (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 0 ∧ y = 0) ∨
  (a = 12 ∧ v = 6 ∧ w = 14 ∧ x = 1 ∧ y = 0) ∨
  (a = 13 ∧ v = 7 ∧ w = 15 ∧ x = 0 ∧ y = 0) ∨
  (a = 13 ∧ v = 8 ∧ w = 16 ∧ x = 1 ∧ y = 0) ∨
  (a = 14 ∧ v = 9 ∧ w = 17 + y ∧ x = 0 ∧ z = y) ∨
  (a = 14 ∧ v = 10 ∧ w = 9 ∧ x = 1 ∧ y = 1) ∨
  (a = 17 ∧ v = 15 ∧ w = 14 ∧ x = 0 ∧ y = 1) ∨
  (a = 17 ∧ v = 16 ∧ w = 15 ∧ x = 1 ∧ y = 1)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9)))))
        (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) := by
  exact P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixEighthAncestors.actual196000_terminal100_ten_one_six_eighth_ancestors
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100TenOneSixEighthAncestors.actual196000_terminal100_ten_one_six_eighth_ancestors
