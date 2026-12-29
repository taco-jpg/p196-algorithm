import P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourAncestorEleven
import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole original21 selected-ancestor result. The existing
upstream carry state and SAME terminal reverseG6=1 narrow original U6
to5,6,7, without a new global-hit or low-terminal-column premise. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventh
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
open P196.Direct196Nongrowth.Earlier000Terminal100NineFollowingFourth
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenAncestor
open P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenSevenSixth
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourth
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalNineGlobalFifth
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourSixth
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts

open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSixth
open P196.Direct196Nongrowth.Earlier000NineThirteenSixteenSixObstruction

open P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourAncestorEleven
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh

private theorem reverse_one_lower (a x : Nat) (hx : x ≤ 1)
    (hReverse : 1 = (a + x) / 10) : 9 ≤ a := by omega

theorem actual196000_terminal100_nine_thirteen_four_seventh_choices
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
    ((((((((((((((((TerminalFourthNineContract T L W Z p g d ∧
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
      columnSum p L 6 = 5 ∨ columnSum p L 6 = 6 ∨ columnSum p L 6 = 7) := by
  have hOld := actual196000_terminal100_nine_thirteen_four_ancestor_eleven
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  refine ⟨hOld, ?_⟩
  intro hG9 hU13 hG4
  obtain ⟨_a, _K, _e, _J, _b, _H, hWitness⟩ := hOld.2
  have hTwoWitness := hWitness.1
  have hUpstream : NineThirteenFourUpstream (columnSum p L) L :=
    (hTwoWitness.2 hG9 hU13 hG4).1
  have hPreviousWitness := hTwoWitness.1
  have hMatched := hPreviousWitness.1.1.2 hG9 hU13
  have hL7 : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 10) hMatched.1.2.2.2
  have hOlderTerminal := hOld.1.1
  have hPrevious := hOlderTerminal.1
  have hFollowing := hPrevious.1.1.1
  have hInput := hFollowing.1
  have hPrior := hInput.1
  have hExit := hPrior.1
  have hSpatial := hExit.1
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hWL : W = L := hSpatial.2.1
  have hUGMap : ∀ i, i < W → nextColumns r L i = columnSum g W i :=
    hSpatial.2.2.1
  have hW7 : 7 ≤ W := by simpa only [hWL] using hL7
  have h6W : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW7
  have hTerminal := hOlderTerminal.2 hG9 hG4
  have hPorts : NineFourSixthPorts (columnSum g W) W := hTerminal.2.2
  obtain ⟨_hG5, _hE4, _hB4, _hE5, _hB5,
    _hGL5, _hEL5, _hBL5, _hGL6, _hEL6, _hBL6,
    _hGB4, _hEB4, _hBB4, _hEB5, _hBB5, _hGB5, hBackG6, _hEB6, _hBB6⟩ := hPorts
  have hGAdmissible : Admissible W (columnSum g W) := canonical_admissible _ _ _ hg
  have hReverse : 1 =
      (columnSum g W 6 + carry (columnSum g W) (W - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackG6] using
      (folded_carry_transition (columnSum g W) W 6 h6W hGAdmissible.2.2.2.1).2
  have hBit := carry_bounded (columnSum g W) W hGAdmissible.2.2.1
    (W - 7) (Nat.sub_le W 7)
  have hG6Lower : 9 ≤ columnSum g W 6 := reverse_one_lower _ _ hBit hReverse
  have hMapG6 : nextColumns r L 6 = columnSum g W 6 := hUGMap 6 h6W
  have hRawG6Lower : 9 ≤ nextColumns r L 6 := by
    simpa only [hMapG6] using hG6Lower
  have hNew := physical_nine_thirteen_four_seventh_choices u L
    (canonical_admissible _ _ _ hp) hL7 hcU hcV hcR hUpstream hRawG6Lower
  exact hNew.2

#print axioms actual196000_terminal100_nine_thirteen_four_seventh_choices
end P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenFourSeventh
