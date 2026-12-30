import P196.Direct196Nongrowth.Earlier000Terminal100NineNinthTenExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100LowSixExcluded
open P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000Terminal100NineSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open P196.Direct196Nongrowth.Earlier000Terminal100NineExitStates
open P196.Direct196Nongrowth.Earlier000TwelveFourthReverseOne
open P196.Direct196Nongrowth.Earlier000Terminal100NineTwelveExcluded
open P196.Direct196Nongrowth.Earlier000TwelveFourthExcluded
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.Earlier000Terminal100InputTwelveExcluded
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000AncestorFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100NineFollowingFourth
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenAncestor
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenSevenSixth
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalNineGlobalFifth
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourSixth
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSixth
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourAncestorEleven
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventh
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventhProfiles
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventhAncestors
open P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourOlderSeventh
open P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineSevenThreeExcluded
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineSevenTwelveSuccessors
open P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineSevenFourteenEighth
open P196.Direct196Nongrowth.Earlier000NineSevenEighteenNinthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineSevenEighteenNinth
open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineUpperNinth
open P196.Direct196Nongrowth.Earlier000NineNinthAncestorRows
open P196.Direct196Nongrowth.Earlier000NineNinthAncestorPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineNinthAncestors
open P196.Direct196Nongrowth.Earlier000NineThirteenFifteenBoundary
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFifteen
open P196.Direct196Nongrowth.Earlier000Terminal100NineGlobalFifth
open P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventhGlobal
open P196.Direct196Nongrowth.Earlier000Terminal100NineMaximumExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

open P196.Direct196Nongrowth.Earlier000Terminal100NineNinthTwelveExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100NineNinthTenExcluded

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
    (hpal : Palindrome (orbit 196 (T + 1))) :
    ((((((((((((((((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       OutputNineFourthPorts (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1))))) ∧
       ExitLowProfile (u j) (v j) (r j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         OutputNineExitPorts (u j) (v j) (r j)
           (carry u (j + 1)) (carry v (j + 1)) (carry r (j + 1))
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L)))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (TerminalFourthMap (columnSum g W) W ∧ NineOrdinaryFourth (columnSum g W) W) ∧
      6 ≤ W ∧ NineFourSixthPorts (columnSum g W) W)) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      NineThirteenSeventhCases (columnSum p L 6)
        (nextColumns (columnSum p L) L 6)
        (nextColumns (nextColumns (columnSum p L) L) L 6)
        (columnSum g W 6)
        (carry (columnSum p L) (L - 7))
        (carry (nextColumns (columnSum p L) L) (L - 7))
        (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)))) ∧
    (∃ a K e J b H,
      (((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      ((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H))) ∧
    (∃ a K e J b H,
      (((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3))) ∧
    (∃ a K e J b H,
      ((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
    (∃ a K e J b H,
      (((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
    (∃ a K e J b H,
      ((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H)))) ∧
    (∃ a K e J b H,
      (((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L))) ∧
    (∃ a K e J b H,
      ((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
    (∃ a K e J b H,
      (((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        ThirteenFifteenNinthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J))) ∧
    (∃ a K e J b H,
      ((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        ThirteenFifteenNinthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum p L 9 ≠ 12))) ∧
    ((((((((((((((((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       OutputNineFourthPorts (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1))))) ∧
       ExitLowProfile (u j) (v j) (r j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         OutputNineExitPorts (u j) (v j) (r j)
           (carry u (j + 1)) (carry v (j + 1)) (carry r (j + 1))
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L)))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (TerminalFourthMap (columnSum g W) W ∧ NineOrdinaryFourth (columnSum g W) W) ∧
      6 ≤ W ∧ NineFourSixthPorts (columnSum g W) W)) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      NineThirteenSeventhCases (columnSum p L 6)
        (nextColumns (columnSum p L) L 6)
        (nextColumns (nextColumns (columnSum p L) L) L 6)
        (columnSum g W 6)
        (carry (columnSum p L) (L - 7))
        (carry (nextColumns (columnSum p L) L) (L - 7))
        (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)))) ∧
    (∃ a K e J b H,
      (((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      ((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H))) ∧
    (∃ a K e J b H,
      (((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3))) ∧
    (∃ a K e J b H,
      ((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
    (∃ a K e J b H,
      (((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
    (∃ a K e J b H,
      ((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H)))) ∧
    (∃ a K e J b H,
      (((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L))) ∧
    (∃ a K e J b H,
      ((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
    (∃ a K e J b H,
      (((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        ThirteenFifteenNinthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J))) ∧
    (((((((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       OutputNineFourthPorts (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1))))) ∧
       ExitLowProfile (u j) (v j) (r j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         OutputNineExitPorts (u j) (v j) (r j)
           (carry u (j + 1)) (carry v (j + 1)) (carry r (j + 1))
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L)))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (TerminalFourthMap (columnSum g W) W ∧ NineOrdinaryFourth (columnSum g W) W) ∧
      6 ≤ W ∧ NineFourSixthPorts (columnSum g W) W)) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      NineThirteenSeventhCases (columnSum p L 6)
        (nextColumns (columnSum p L) L 6)
        (nextColumns (nextColumns (columnSum p L) L) L 6)
        (columnSum g W 6)
        (carry (columnSum p L) (L - 7))
        (carry (nextColumns (columnSum p L) L) (L - 7))
        (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)))) ∧
    ((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       OutputNineFourthPorts (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (columnSum g W j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         OutputNineFourthPorts (u j) (v j) (r j)
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1))))) ∧
       ExitLowProfile (u j) (v j) (r j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         OutputNineExitPorts (u j) (v j) (r j)
           (carry u (j + 1)) (carry v (j + 1)) (carry r (j + 1))
           (carry u (L - (j + 1))) (carry v (L - (j + 1)))
           (carry r (L - (j + 1)))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L)))) ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧
    (columnSum g W 3 = 9 →
      (TerminalFourthMap (columnSum g W) W ∧ 4 ≤ columnSum g W 4) ∧
      NineOrdinaryFourth (columnSum g W) W ∧
      columnSum g W 4 ≠ 8 ∧ columnSum g W 4 ≠ 12 ∧ columnSum g W 4 ≠ 17)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 16)) ∧
      NineThirteenSeventhLowCases (columnSum p L 6)
        (nextColumns (columnSum p L) L 6)
        (nextColumns (nextColumns (columnSum p L) L) L 6)
        (columnSum g W 6)
        (carry (columnSum p L) (L - 7))
        (carry (nextColumns (columnSum p L) L) (L - 7))
        (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)))) ∧
    (∃ a K e J b H,
      ((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        ThirteenFifteenNinthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 ≠ 15))) ∧
    (∃ a K e J b H,
      (((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        NineThirteenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        NineThirteenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       NineThirteenFourUpstream (columnSum p L) L ∧
       NineThirteenFourAncestorSixth (columnSum e J) (columnSum a K)
         (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourSeventhAncestorResult
          (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        NineThirteenFourOlderSeventhPorts (columnSum b H) (columnSum e J) H)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        NineSevenTwelveSuccessorPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        SevenFourteenEighthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (SevenEighteenNinthPorts (columnSum b H) (columnSum e J) (columnSum a K) H ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NineUpperNinthPorts (columnSum p L) L)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        NinthMatchedAncestorPorts (columnSum e J) (columnSum a K) (columnSum p L) H J K)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        ThirteenFifteenNinthPorts
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum p L 9 ≠ 12)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum p L 9 ≠ 10 ∧
        (columnSum p L 9 = 9 ∨ columnSum p L 9 = 11 ∨ columnSum p L 9 = 14))) := by
  exact actual196000_terminal100_nine_ninth_ten_excluded T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hpal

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
    (hpal : Palindrome (orbit 196 (T + 1))) :
    ((((((((((((((((((((((((((((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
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
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       (((u 3) = 9 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 12 ∧ (v 3) = 4 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 13 ∧ (v 3) = 6 ∧ (r 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1)))) ∧
       ((u j) / 10 = 1 ∧
  (((u j) = 12 ∧ (v j) = 4 + (carry u (L - (j + 1))) ∧ (r j) = 9 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧ ((v j) + 1) / 10 = 0) ∨
   ((u j) = 13 ∧ (v j) = 6 + (carry u (L - (j + 1))) ∧ (r j) = 13 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧
     ((v j) + 1) / 10 = 0 ∧ (r j) / 10 = 1) ∨
   ((u j) = 14 ∧ (v j) = 8 + (carry u (L - (j + 1))) ∧ ((v j) + 1) / 10 = (carry u (L - (j + 1))) ∧
     (((carry u (L - (j + 1))) = 0 ∧ (r j) = 17 + (carry v (L - (j + 1))) ∧ (r j) / 10 = 1) ∨
      ((carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (r j) = 9 ∧ (r j) / 10 = 0))))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         (((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 1 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 1 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1)))))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8)))))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) (columnSum g W) W) ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0) (columnSum g W) W)) ∧
      6 ≤ W ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  g 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry g 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry g (N - 4) = 0 ∧
  carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 ∧
  carry e (N - 4) = 1 ∧ carry b (N - 4) = 1 ∧
  carry g (N - 5) = 1 ∧ carry g (N - 6) = 1 ∧
  carry e (N - 5) = 0 ∧ carry b (N - 5) = 1) (columnSum g W) W))) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K)))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      (((columnSum p L 6) = 5 ∧ (nextColumns (columnSum p L) L 6) = 11 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 4 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 12 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 6 ∧ (columnSum g W 6) = 14 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 7 ∧ (columnSum g W 6) = 15 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 8 ∧ (columnSum g W 6) = 17 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 7 ∧ (nextColumns (columnSum p L) L 6) = 14 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 9 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0)))) ∧
    (∃ a K e J b H,
      (((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K)))) ∧
    (∃ a K e J b H,
      ((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H)))) ∧
    (∃ a K e J b H,
      (((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3))) ∧
    (∃ a K e J b H,
      ((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)))) ∧
    (∃ a K e J b H,
      (((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)))) ∧
    (∃ a K e J b H,
      ((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H)))) ∧
    (∃ a K e J b H,
      (((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L)))) ∧
    (∃ a K e J b H,
      ((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K)))) ∧
    (∃ a K e J b H,
      (((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        (fun (b s q u : Nat → Nat) (H J : Nat) =>
b 8 = 5 ∧ b 9 = 9 ∧ carry b 9 = 0 ∧ carry b (H - 8) = 0 ∧
  carry b 10 = 0 ∧ carry b (H - 9) = 1 ∧ carry b (H - 10) = 1 ∧
  carry s (J - 10) = 0 ∧ q 9 = 11 ∧ u 9 = 10)
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J))) ∧
    (∃ a K e J b H,
      ((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        (fun (b s q u : Nat → Nat) (H J : Nat) =>
b 8 = 5 ∧ b 9 = 9 ∧ carry b 9 = 0 ∧ carry b (H - 8) = 0 ∧
  carry b 10 = 0 ∧ carry b (H - 9) = 1 ∧ carry b (H - 10) = 1 ∧
  carry s (J - 10) = 0 ∧ q 9 = 11 ∧ u 9 = 10)
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum p L 9 ≠ 12))) ∧
    ((((((((((((((((((((((((((((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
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
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       (((u 3) = 9 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 12 ∧ (v 3) = 4 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 13 ∧ (v 3) = 6 ∧ (r 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1)))) ∧
       ((u j) / 10 = 1 ∧
  (((u j) = 12 ∧ (v j) = 4 + (carry u (L - (j + 1))) ∧ (r j) = 9 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧ ((v j) + 1) / 10 = 0) ∨
   ((u j) = 13 ∧ (v j) = 6 + (carry u (L - (j + 1))) ∧ (r j) = 13 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧
     ((v j) + 1) / 10 = 0 ∧ (r j) / 10 = 1) ∨
   ((u j) = 14 ∧ (v j) = 8 + (carry u (L - (j + 1))) ∧ ((v j) + 1) / 10 = (carry u (L - (j + 1))) ∧
     (((carry u (L - (j + 1))) = 0 ∧ (r j) = 17 + (carry v (L - (j + 1))) ∧ (r j) / 10 = 1) ∨
      ((carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (r j) = 9 ∧ (r j) / 10 = 0))))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         (((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 1 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 1 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1)))))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8)))))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) (columnSum g W) W) ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0) (columnSum g W) W)) ∧
      6 ≤ W ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  g 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry g 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry g (N - 4) = 0 ∧
  carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 ∧
  carry e (N - 4) = 1 ∧ carry b (N - 4) = 1 ∧
  carry g (N - 5) = 1 ∧ carry g (N - 6) = 1 ∧
  carry e (N - 5) = 0 ∧ carry b (N - 5) = 1) (columnSum g W) W))) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K)))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      (((columnSum p L 6) = 5 ∧ (nextColumns (columnSum p L) L 6) = 11 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 4 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 12 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 6 ∧ (columnSum g W 6) = 14 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 7 ∧ (columnSum g W 6) = 15 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 8 ∧ (columnSum g W 6) = 17 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 7 ∧ (nextColumns (columnSum p L) L 6) = 14 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 9 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0)))) ∧
    (∃ a K e J b H,
      (((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K)))) ∧
    (∃ a K e J b H,
      ((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H)))) ∧
    (∃ a K e J b H,
      (((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3))) ∧
    (∃ a K e J b H,
      ((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L)))) ∧
    (∃ a K e J b H,
      (((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)))) ∧
    (∃ a K e J b H,
      ((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H)))) ∧
    (∃ a K e J b H,
      (((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L)))) ∧
    (∃ a K e J b H,
      ((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K)))) ∧
    (∃ a K e J b H,
      (((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        (fun (b s q u : Nat → Nat) (H J : Nat) =>
b 8 = 5 ∧ b 9 = 9 ∧ carry b 9 = 0 ∧ carry b (H - 8) = 0 ∧
  carry b 10 = 0 ∧ carry b (H - 9) = 1 ∧ carry b (H - 10) = 1 ∧
  carry s (J - 10) = 0 ∧ q 9 = 11 ∧ u 9 = 10)
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J))) ∧
    (((((((((((((((((((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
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
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       (((u 3) = 9 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 12 ∧ (v 3) = 4 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 13 ∧ (v 3) = 6 ∧ (r 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1)))) ∧
       ((u j) / 10 = 1 ∧
  (((u j) = 12 ∧ (v j) = 4 + (carry u (L - (j + 1))) ∧ (r j) = 9 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧ ((v j) + 1) / 10 = 0) ∨
   ((u j) = 13 ∧ (v j) = 6 + (carry u (L - (j + 1))) ∧ (r j) = 13 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧
     ((v j) + 1) / 10 = 0 ∧ (r j) / 10 = 1) ∨
   ((u j) = 14 ∧ (v j) = 8 + (carry u (L - (j + 1))) ∧ ((v j) + 1) / 10 = (carry u (L - (j + 1))) ∧
     (((carry u (L - (j + 1))) = 0 ∧ (r j) = 17 + (carry v (L - (j + 1))) ∧ (r j) / 10 = 1) ∨
      ((carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (r j) = 9 ∧ (r j) / 10 = 0))))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         (((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 1 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 1 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1)))))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8)))))) ∧
    (columnSum g W 3 = 9 → columnSum g W 4 = 4 →
      (((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) (columnSum g W) W) ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0) (columnSum g W) W)) ∧
      6 ≤ W ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  g 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry g 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry g (N - 4) = 0 ∧
  carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 ∧
  carry e (N - 4) = 1 ∧ carry b (N - 4) = 1 ∧
  carry g (N - 5) = 1 ∧ carry g (N - 6) = 1 ∧
  carry e (N - 5) = 0 ∧ carry b (N - 5) = 1) (columnSum g W) W))) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K)))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1))) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 18)) ∧
      (((columnSum p L 6) = 5 ∧ (nextColumns (columnSum p L) L 6) = 11 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 4 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 12 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 6 ∧ (columnSum g W 6) = 14 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 7 ∧ (columnSum g W 6) = 15 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 8 ∧ (columnSum g W 6) = 17 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 7 ∧ (nextColumns (columnSum p L) L 6) = 14 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 9 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0)))) ∧
    ((((((((((((((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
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
    columnSum g W 3 ≠ 4 ∧ columnSum g W 3 ≠ 5) ∧
    columnSum g W 3 ≠ 6) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     W = L ∧
     (∀ i, i < W → nextColumns r L i = columnSum g W i) ∧
     (columnSum g W 3 = 9 →
       (((u 3) = 9 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 12 ∧ (v 3) = 4 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 13 ∧ (v 3) = 6 ∧ (r 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 9 ∧ (r 3) = 9 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1))) ∧
     ∃ j, 3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, (3 ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, 3 ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ columnSum g W i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (columnSum g W j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14) ∧
       (columnSum g W j = 9 →
         (((u j) = 9 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
    ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1)))) ∧
       ((u j) / 10 = 1 ∧
  (((u j) = 12 ∧ (v j) = 4 + (carry u (L - (j + 1))) ∧ (r j) = 9 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧ ((v j) + 1) / 10 = 0) ∨
   ((u j) = 13 ∧ (v j) = 6 + (carry u (L - (j + 1))) ∧ (r j) = 13 + 2 * (carry u (L - (j + 1))) + (carry v (L - (j + 1))) ∧
     ((v j) + 1) / 10 = 0 ∧ (r j) / 10 = 1) ∨
   ((u j) = 14 ∧ (v j) = 8 + (carry u (L - (j + 1))) ∧ ((v j) + 1) / 10 = (carry u (L - (j + 1))) ∧
     (((carry u (L - (j + 1))) = 0 ∧ (r j) = 17 + (carry v (L - (j + 1))) ∧ (r j) / 10 = 1) ∨
      ((carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (r j) = 9 ∧ (r j) / 10 = 0))))) ∧
       carry u (j + 1) = 1 ∧
       carry v (j + 1) = (v j + 1) / 10 ∧
       carry r (j + 1) = r j / 10 ∧
       (columnSum g W j = 9 →
         (((u j) = 12 ∧ (v j) = 4 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 13 ∧ (v j) = 6 ∧ (r j) = 14 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 0 ∧ (carry r (j + 1)) = 1 ∧
    (carry u (L - (j + 1))) = 0 ∧ (carry v (L - (j + 1))) = 1 ∧ (carry r (L - (j + 1))) = 1) ∨
  ((u j) = 14 ∧ (v j) = 9 ∧ (r j) = 9 ∧ (carry u (j + 1)) = 1 ∧ (carry v (j + 1)) = 1 ∧ (carry r (j + 1)) = 0 ∧
    (carry u (L - (j + 1))) = 1 ∧ (carry v (L - (j + 1))) = 0 ∧ (carry r (L - (j + 1))) = 1))))) ∧
    ((columnSum p L 3 = 12 →
      10 ≤ columnSum p L 4 ∧ carry (columnSum p L) (L - 4) = 1) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 ≠ 12))) ∧
    columnSum p L 3 ≠ 12 ∧
    (columnSum p L 3 = 9 ∨ columnSum p L 3 = 13 ∨ columnSum p L 3 = 14)) ∧
    (columnSum g W 3 = 9 →
      4 ≤ columnSum g W 4 ∧
      (columnSum p L 3 = 13 →
        columnSum p L 4 = 7 ∨ columnSum p L 4 = 8))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1)))))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8)))))) ∧
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧
    (columnSum g W 3 = 9 →
      (((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) (columnSum g W) W) ∧ 4 ≤ columnSum g W 4) ∧
      ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0) (columnSum g W) W) ∧
      columnSum g W 4 ≠ 8 ∧ columnSum g W 4 ≠ 12 ∧ columnSum g W 4 ≠ 17)) ∧
    (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
      (columnSum g W 6 = 9 ∨ (14 ≤ columnSum g W 6 ∧ columnSum g W 6 ≤ 16)) ∧
      (((columnSum p L 6) = 5 ∧ (nextColumns (columnSum p L) L 6) = 11 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 4 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 12 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 6 ∧ (columnSum g W 6) = 14 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 1) ∨
  ((columnSum p L 6) = 6 ∧ (nextColumns (columnSum p L) L 6) = 13 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 7 ∧ (columnSum g W 6) = 15 + (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ∧ (carry (columnSum p L) (L - 7)) = 1 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) ≤ 1) ∨
  ((columnSum p L 6) = 7 ∧ (nextColumns (columnSum p L) L 6) = 14 ∧ (nextColumns (nextColumns (columnSum p L) L) L 6) = 9 ∧ (columnSum g W 6) = 9 ∧ (carry (columnSum p L) (L - 7)) = 0 ∧ (carry (nextColumns (columnSum p L) L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns (columnSum p L) L) L) (L - 7)) = 0)))) ∧
    (∃ a K e J b H,
      ((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        (fun (b s q u : Nat → Nat) (H J : Nat) =>
b 8 = 5 ∧ b 9 = 9 ∧ carry b 9 = 0 ∧ carry b (H - 8) = 0 ∧
  carry b 10 = 0 ∧ carry b (H - 9) = 1 ∧ carry b (H - 10) = 1 ∧
  carry s (J - 10) = 0 ∧ q 9 = 11 ∧ u 9 = 10)
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 ≠ 15))) ∧
    (∃ a K e J b H,
      (((((((((((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        ((columnSum e J) 3 = 11 ∧ (columnSum a K) 3 = 3 ∧ carry (columnSum e J) 4 = 1 ∧ carry (columnSum a K) 4 = 0 ∧
  carry (columnSum e J) ((J) - 4) = 1 ∧ carry (columnSum e J) 5 = 1 ∧
  carry (columnSum a K) ((K) - 4) = ((columnSum a K) 4 + carry (columnSum a K) ((K) - 5)) / 10 ∧
  (columnSum a K) 4 + 20 = 2 * (columnSum e J) 4 + 1 + carry (columnSum e J) ((J) - 5) ∧
  (columnSum p L) 4 = (columnSum a K) 4 % 10 + (3 + carry (columnSum a K) ((K) - 4)) % 10 ∧
  ((((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 4 ∧ ((columnSum e J) 4) = 11 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 7 ∧ ((columnSum a K) 4) = 13 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 1) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 5 ∧ ((columnSum e J) 4) = 12 ∧ (carry (columnSum a K) ((K) - 4)) = 0 ∧ (carry (columnSum e J) ((J) - 5)) = 0 ∧ (carry (columnSum a K) 5) = 0) ∨
  (((columnSum p L) 4) = 8 ∧ ((columnSum a K) 4) = 14 ∧ ((columnSum e J) 4) = 16 ∧ (carry (columnSum a K) ((K) - 4)) = 1 ∧ (carry (columnSum e J) ((J) - 5)) = 1 ∧ (carry (columnSum a K) 5) = 1))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 ∨ nextColumns (columnSum b H) (H) 4 = 12 ∨ nextColumns (columnSum b H) (H) 4 = 16) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1 ∧
  (nextColumns (columnSum b H) (H) 4 = 11 → (nextColumns (columnSum b H) (H) 3 = 11 ∧ nextColumns (columnSum b H) (H) 4 = 11 ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = 2 + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (columnSum b H) (H) 5 ∧ nextColumns (columnSum b H) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 → (nextColumns (columnSum b H) (H) 3 = 11 ∧
  (12 ≤ nextColumns (columnSum b H) (H) 4 ∧ nextColumns (columnSum b H) (H) 4 ≤ 18) ∧
  (columnSum b H) 3 = 9 + 9 * carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 4 = carry (columnSum b H) ((H) - 3) ∧
  carry (columnSum b H) 3 ≤ carry (columnSum b H) ((H) - 3) ∧
  (carry (columnSum b H) ((H) - 3) = 0 → carry (columnSum b H) ((H) - 4) = 0) ∧
  (columnSum b H) 4 = (nextColumns (columnSum b H) (H) 4 - 9) + 9 * carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) 5 = carry (columnSum b H) ((H) - 4) ∧
  carry (columnSum b H) ((H) - 3) = ((columnSum b H) 3 + carry (columnSum b H) ((H) - 4)) / 10 ∧
  carry (columnSum b H) ((H) - 4) = ((columnSum b H) 4 + carry (columnSum b H) ((H) - 5)) / 10 ∧
  (nextColumns (columnSum b H) (H) 4 = 18 →
    (((carry (columnSum b H) ((H) - 3)) = 0 ∧ (carry (columnSum b H) ((H) - 4)) = 0 ∧ ((columnSum b H) 4) = 9 ∧ (carry (columnSum b H) ((H) - 5)) = 0) ∨
  ((carry (columnSum b H) ((H) - 3)) = 1 ∧ (carry (columnSum b H) ((H) - 4)) = 1 ∧ ((columnSum b H) 4) = 18))) ∧
  nextColumns (columnSum b H) (H) 4 ≤ nextColumns (columnSum b H) (H) 5 + 10 ∧
  nextColumns (columnSum b H) (H) 5 ≤ nextColumns (columnSum b H) (H) 4 + 1))) ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        carry (columnSum b H) 5 = carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 →
        ((columnSum p L) 4 = 7 →
    5 ≤ (columnSum p L) 5 ∧
    (((columnSum a K) 4 = 4 ∧ (columnSum e J) 4 = 11 ∧ 10 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 12) ∨
     ((columnSum a K) 4 = 13 ∧ (columnSum e J) 4 = 16 ∧ 6 ≤ (columnSum e J) 5 ∧ (columnSum e J) 5 ≤ 8))))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
       ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) (columnSum p L) L) ∧
       ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 4 = 7 ∧ columnSum p L 5 = 8 ∧
        columnSum a K 4 = 4 ∧ columnSum e J 4 = 11 ∧
        columnSum a K 5 = 4 ∧ columnSum e J 5 = 11 ∧
        carry (columnSum a K) (K - 5) = 0 ∧
        carry (columnSum a K) 6 = 0 ∧ carry (columnSum e J) (J - 6) = 1)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (s q u : Nat → Nat) (J K : Nat) =>
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  ((fun (u q s z e : Nat) =>
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)) (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7)))) (columnSum e J) (columnSum a K) (columnSum p L) J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) (columnSum b H) (columnSum e J) H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum a K 6 ≠ 3)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 →
        columnSum a K 6 = 12 ∧ columnSum e J 6 = 15 ∧
        ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum e J 8 = 18 →
        (((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) (columnSum b H) (columnSum e J) (columnSum a K) H) ∧ 11 ≤ H))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ ((fun (u : Nat → Nat) (L i : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0) u L 9) ∧
  ((fun (a b c x y z : Nat) =>
(a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
  ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (10 ≤ a ∧ a ≤ 12 ∧ b + 20 = 2 * a + x ∧
     c = 2 * b + 1 + y ∧ b ≤ 4 ∧ c + z ≤ 9) ∨
   (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0))) (u 9) (v 9) (r 9)
    (carry u (L - 10)) (carry v (L - 10)) (carry r (L - 10)))) (columnSum p L) L))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        ((fun (s q u : Nat → Nat) (H J K : Nat) =>
12 ≤ H ∧
  (s 8 = 13 → s 9 ≤ 15 ∧
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9))) ∧
  (s 8 = 18 →
    (fun (s q u x z : Nat) =>
(s = 10 ∧ q = 1 + x ∧ u = 9 + x ∧ z = 0) ∨
  (s = 11 ∧ q = 3 + x ∧ u = 11 + x ∧ z = 0) ∨
  (s = 12 ∧ q = 6 ∧ u = 14 ∧ x = 1 ∧ z = 0) ∨
  (s = 14 ∧ q = 10 ∧ u = 9 ∧ x = 1 ∧ z = 1) ∨
  (s = 15 ∧ q = 11 + x ∧ u = 10 + x ∧ z = 1) ∨
  (s = 16 ∧ q = 13 ∧ u = 12 ∧ x = 0 ∧ z = 1) ∨
  (s = 17 ∧ q = 15 ∧ u = 14 ∧ x = 0 ∧ z = 1)) (s 9 + 10) (q 9) (u 9)
      (carry s (J - 10)) (carry q (K - 9)))) (columnSum e J) (columnSum a K) (columnSum p L) H J K))) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum e J 8 = 13 → columnSum e J 9 = 15 →
        (fun (b s q u : Nat → Nat) (H J : Nat) =>
b 8 = 5 ∧ b 9 = 9 ∧ carry b 9 = 0 ∧ carry b (H - 8) = 0 ∧
  carry b 10 = 0 ∧ carry b (H - 9) = 1 ∧ carry b (H - 10) = 1 ∧
  carry s (J - 10) = 0 ∧ q 9 = 11 ∧ u 9 = 10)
          (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum p L 9 ≠ 12)) ∧
      (columnSum g W 3 = 9 → columnSum p L 3 = 13 → columnSum g W 4 = 4 →
        columnSum p L 6 = 7 → columnSum e J 7 = 14 →
        columnSum p L 9 ≠ 10 ∧
        (columnSum p L 9 = 9 ∨ columnSum p L 9 = 11 ∨ columnSum p L 9 = 14))) := by
  exact actual196000_terminal100_nine_ninth_ten_excluded T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hpal

#print axioms actual196000_terminal100_nine_ninth_ten_excluded
