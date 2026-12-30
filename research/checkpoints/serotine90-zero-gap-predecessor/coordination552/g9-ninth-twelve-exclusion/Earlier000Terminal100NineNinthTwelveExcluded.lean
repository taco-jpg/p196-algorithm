import P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFifteen
import P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original21 maximum parent and its SAME B/S/Q/U witness.
The selected ninth row cannot have U9=12: original Q9=4/13 gives U10>=3,
whereas the accepted triple-zero bound on the SAME U/V/R gives U10<=1. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100NineNinthTwelveExcluded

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
open P196.Direct196Nongrowth.Earlier000NineNinthTwelveObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem twelve_matched_q_sources
    (s q u x z : Nat) (hx : x ≤ 1)
    (hRows : NinthMatchedAncestorRows s q u x z) (hU : u = 12) :
    q = 4 ∨ q = 13 := by
  rcases hRows with h10 | h11 | h12 | h14 | h15 | h16 | h17 <;> omega

theorem actual196000_terminal100_nine_ninth_twelve_excluded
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
    (hD2 : columnSum d Z 2 ≤ 9) :
    (((((((((((((((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
        columnSum p L 6 = 7 → columnSum e J 7 = 14 → columnSum p L 9 ≠ 12)) := by
  have hOld := actual196000_terminal100_nine_thirteen_fifteen
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  refine ⟨hOld, ?_⟩
  obtain ⟨a, K, e, J, b, H, hWitness⟩ := hOld.2
  refine ⟨a, K, e, J, b, H, hWitness, ?_⟩
  intro hG9 hU13 hG4 hU6 hS14 hU12
  have hNinthWitness := hWitness.1
  have hNinth : NinthMatchedAncestorPorts
      (columnSum e J) (columnSum a K) (columnSum p L) H J K :=
    hNinthWitness.2 hG9 hU13 hG4 hU6 hS14
  have hUpper : NineUpperNinthPorts (columnSum p L) L :=
    hNinthWitness.1.2 hG9 hU13 hG4 hU6 hS14
  have hEighth : SevenFourteenEighthPorts
      (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K :=
    hNinthWitness.1.1.1.2 hG9 hU13 hG4 hU6 hS14
  obtain ⟨hQCan, hSCan, _hBCan, hHistory, _hFourth, _hAge,
    _hH6, hJH, _hIncoming, _hMapBS, _hIterWidth, _hIterMap, _hHigh⟩ :=
    hNinthWitness.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQU, _hMapSQ,
    _hPairWidth, _hPairMap, hQ, _hS⟩ := hHistory
  have hJ13 : 13 ≤ J := by
    rw [hJH]
    exact Nat.add_le_add_right hNinth.1 1
  have hK13 : 13 ≤ K := by
    simpa only [hKJ] using hJ13
  have hL14 : 14 ≤ L := by
    rw [hLK]
    exact Nat.add_le_add_right hK13 1
  have hL12 : 12 ≤ L := Nat.le_trans (by decide : 12 ≤ 14) hL14
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ hQCan
  have hs : Admissible J (columnSum e J) := canonical_admissible _ _ _ hSCan
  have hu : Admissible L (columnSum p L) := canonical_admissible _ _ _ hp
  have hInnerS : carry (columnSum e J) (J - 10) ≤ 1 :=
    carry_bounded (columnSum e J) J hs.2.2.1 (J - 10) (Nat.sub_le J 10)
  have hQ9 : columnSum a K 9 = 4 ∨ columnSum a K 9 = 13 := by
    rcases hEighth.2.1 with h13 | h18
    · exact twelve_matched_q_sources
        (columnSum e J 9) (columnSum a K 9) (columnSum p L 9)
        (carry (columnSum e J) (J - 10)) (carry (columnSum a K) (K - 9))
        hInnerS (hNinth.2.1 h13.1).2 hU12
    · exact twelve_matched_q_sources
        (columnSum e J 9 + 10) (columnSum a K 9) (columnSum p L 9)
        (carry (columnSum e J) (J - 10)) (carry (columnSum a K) (K - 9))
        hInnerS (hNinth.2.2 h18.1) hU12
  exact physical_ninth_twelve_impossible
    (columnSum a K) (columnSum p L) K L hq hu hLK hL12 hMapQU
    hQ.1 hcU hcV hUpper hQ9 hU12

#print axioms actual196000_terminal100_nine_ninth_twelve_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100NineNinthTwelveExcluded
