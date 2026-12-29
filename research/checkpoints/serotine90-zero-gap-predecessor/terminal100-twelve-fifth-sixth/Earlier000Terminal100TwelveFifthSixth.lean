import P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
import P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth

/-! SOURCE_ONLY_UNCOMPILED.
The entire full22 Two conclusion and its SAME final six-witness history remain.
Under the existing D2=1 branch, the SAME b at T-9 receives the entire full12
B15 sixth-tail result, including its older R/C/E history. No premise is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineSecondPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineCorrelatedFourth
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
open P196.Direct196Nongrowth.Earlier000Terminal100UpstreamFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
open P196.Direct196Nongrowth.Earlier000FifteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthAncestors
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTen
open P196.Direct196Nongrowth.Earlier000Terminal100HighThirteenExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourteenExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthFour
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTwelve
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthThree
open P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta
open P196.Direct196Nongrowth.Earlier000S12IncomingFourth
open P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
open P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
open P196.Direct196Nongrowth.Earlier000S12ActualFifthRemainingPorts
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
open P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
open P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

theorem actual196000_terminal100_twelve_fifth_sixth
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
    (hD3 : columnSum d Z 3 ≤ 9) :
    (((((((((((PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalSecondClassification (columnSum g W) (columnSum d Z) W) ∧
    CorrelatedFourthScalars (columnSum g W 3)
      (carry (columnSum g W) (W - 4)) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    RefinedFourthScalars (columnSum g W 3) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    TerminalAncestorFourthLink (columnSum p L 3) (columnSum g W 3)
      (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
    (((TerminalFourthNineContract T L W Z p g d ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       HighFourthPorts (u 3) (v 3) (r 3) (columnSum g W 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       HighFourthFifthBounds u v r (columnSum g W 3))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 15 →
       FifteenFifthEquations (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
       u 4 = 9 ∧ v 4 = 9 ∧ r 4 = 18 ∧
       carry u (L - 5) = 0 ∧ carry v (L - 5) = 0 ∧
       columnSum g W 4 = 17 + carry r (L - 5) ∧
       (columnSum g W 4 = 17 ∨ columnSum g W 4 = 18))) ∧
    (((((((PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalSecondClassification (columnSum g W) (columnSum d Z) W) ∧
    CorrelatedFourthScalars (columnSum g W 3)
      (carry (columnSum g W) (W - 4)) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    RefinedFourthScalars (columnSum g W 3) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    TerminalAncestorFourthLink (columnSum p L 3) (columnSum g W 3)
      (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
    (((TerminalFourthNineContract T L W Z p g d ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       HighFourthPorts (u 3) (v 3) (r 3) (columnSum g W 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       HighFourthFifthBounds u v r (columnSum g W 3))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 16 →
       5 ≤ u 4 ∧
       HighSixteenFifthResult (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)))) ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)) ∧
      TwelveFifthFourAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2))) ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)) ∧
      TwelveFifthFourAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      TwelveFifthThreeAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2))) ∧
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)) ∧
      TwelveFifthFourAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      TwelveFifthThreeAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      TwelveFifthTwoAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2))) ∧
    (∃ a K e J b H,
      (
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
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)) ∧
      TwelveFifthFourAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      TwelveFifthThreeAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      TwelveFifthTwoAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (columnSum d Z 2 = 1 →
      (let t := T - 9
       let a : Nat := 1
       let d := b
       (((((((((∃ r R c C,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
           (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
           carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
           a ≤ carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
           carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
           carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)))) ∧
           ((((∃ r R c C,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             ((FourteenTwoContract (columnSum r R) R a ∧
               FourthNineInputCases (columnSum r R) R a) ∧
              SevenTwoThirdContract (columnSum c C) C a ∧
              TwoOlderFourthCases (columnSum r R) (columnSum c C) R a))) ∧
           (∃ r R c C e K,
             Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
           (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
           carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
           a ≤ carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
           carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
           carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
             ((FourteenTwoContract (columnSum r R) R a ∧
               FourthNineInputCases (columnSum r R) R a) ∧
              SevenTwoThirdContract (columnSum c C) C a ∧
              TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
             S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K a)) ∧ columnSum d H 4 ≠ 10) ∧ columnSum d H 4 ≠ 12) ∧
         ∃ r R c C e K,
           (Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
           (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
           carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
           a ≤ carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
           carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
           carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
             ((FourteenTwoContract (columnSum r R) R a ∧
               FourthNineInputCases (columnSum r R) R a) ∧
              SevenTwoThirdContract (columnSum c C) C a ∧
              TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
             S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K a) ∧
           RemainingS12FifthPorts (columnSum r R) (columnSum c C)
             (columnSum e K) R K (columnSum d H 4)) ∧
           columnSum d H 4 ≠ 14 ∧
           (∃ r R c C e K,
             ((Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
           (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
           carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
           a ≤ carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
           carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
           carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
             ((FourteenTwoContract (columnSum r R) R a ∧
               FourthNineInputCases (columnSum r R) R a) ∧
              SevenTwoThirdContract (columnSum c C) C a ∧
              TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
             S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K a) ∧
           RemainingS12FifthPorts (columnSum r R) (columnSum c C)
             (columnSum e K) R K (columnSum d H 4)) ∧
             ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K (columnSum d H 4))) ∧
           (∃ r R c C e K,
             (((Canonical (orbit 196 (t - 1)) r R ∧
             Canonical (orbit 196 (t - 2)) c C ∧
             Canonical (orbit 196 (t - 3)) e K ∧
             R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
             nextWidth (columnSum r R) R = H ∧
             (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
             nextWidth (columnSum c C) C = R ∧
             (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
             nextWidth (columnSum e K) K = C ∧
             (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
             (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
           (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
           carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
           carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
             (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
           (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
           carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
           carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
             carry (columnSum e K) K = 1 ∧
             (iterPairs (columnSum c C) C 2).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
             (iterPairs (columnSum e K) K 3).1 = H ∧
             (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
             (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
             carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
             (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
           (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
           carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
           a ≤ carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
           (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
           carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
           carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
             ((FourteenTwoContract (columnSum r R) R a ∧
               FourthNineInputCases (columnSum r R) R a) ∧
              SevenTwoThirdContract (columnSum c C) C a ∧
              TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
             S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K a) ∧
           RemainingS12FifthPorts (columnSum r R) (columnSum c C)
             (columnSum e K) R K (columnSum d H 4)) ∧
             ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
               (columnSum e K) R K (columnSum d H 4)) ∧
             (columnSum d H 4 = 15 →
               FifteenSixthTailPorts (columnSum r R) (columnSum c C) R))
      ))) := by
  have hOld := actual196000_terminal100_twelve_fifth_two
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  obtain ⟨a, K, e, J, b, H, hInherited, hTwoLink⟩ := hOld.2
  refine ⟨hOld, a, K, e, J, b, H, ⟨hInherited, hTwoLink⟩, ?_⟩
  intro hDOne
  have hTwo := hTwoLink hDOne
  have hCase := hTwo.1
  have hSixWitness := hInherited.1.1
  have hTwelve : columnSum e J 3 = 12 := by
    rcases (hSixWitness.1.2 hDOne).2.2 with h13 | hLarge
    · have hBad := h13.2.2.2.1
      rcases hCase with h15 | h16 <;> omega
    · exact hLarge.1
  have hOriginal := hSixWitness.1.1.1
  obtain ⟨_ha, _he, hb, _hHistory, _hAncestor, hAge, hH6, _hJH,
    hGrowingB, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hOriginal
  have hBoundary := hSixWitness.1.1.2.2.2 hTwelve
  have hAgeB : 2 ≤ T - 9 := by omega
  exact actual196_s12_fifteen_sixth
    (T - 9) H 1 b hAgeB hH6 (by decide) hb hGrowingB.2.2.1
    (by simpa only [Nat.reduceMul, Nat.reduceAdd] using hTwo.2.1)
    hBoundary.1 hBoundary.2.1

#print axioms actual196000_terminal100_twelve_fifth_sixth
end P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthSixth
