import Lean
import P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenSixth
import P196.Direct196Nongrowth.Earlier000S12SixteenSeventhLower
import P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The entire original22 upper-join parent 和 SAME tuple are retained.
Under original G3=16, that SAME B cannot have B4=16.
The active seventh column follows from B0=14,B5=17,H≥6 和 symmetry. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenB16Excluded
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 600000
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthFour
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTwelve

open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthThree
open P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta

open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
open P196.Direct196Nongrowth.Earlier000S12SixteenSixthSeventeen
open P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction

open P196.Direct196Nongrowth.Earlier000HighSixteenUpperSixth
open P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual

open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenSixth
open P196.Direct196Nongrowth.Earlier000S12SixteenSeventhLower
open P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction

local macro "RefinedSixteenSecondOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
    `P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth.refined_sixteen_second_one))

local macro "AncestorSixteenTwelve" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
    `P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth.ancestor_sixteen_twelve))

private theorem width_seven_of_fourteen_seventeen
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH6 : 6 ≤ H) (h0 : b 0 = 14) (h5 : b 5 = 17) : 7 ≤ H := by
  by_cases hH : H = 6
  · have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 6) hH6
    have hMirror : H - 1 - 5 = 0 := by omega
    have hSym := hb.2.2.2.1 5 h5H
    have hBad : (17 : Nat) = 14 := by
      simpa only [hMirror, h5, h0] using hSym
    cases hBad
  · omega

theorem actual196000_terminal100_high_sixteen_b16_excluded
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
    ((((((((((((PriorFourthContract T L W Z p g d ∧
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
    ∃ a K e J b H,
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
      (columnSum g W 3 = 16 → columnSum b H 4 = 16 →
      W = L ∧ (∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum p L) L) L) L i =
        columnSum g W i) ∧
      columnSum b H 5 = 17 ∧
      (((columnSum e J) 5 = 15 ∧ (columnSum a K) 5 = 10 + carry (columnSum e J) (J-6) ∧
    (columnSum p L) 5 = 6 + carry (columnSum e J) (J-6) ∧ carry (columnSum e J) (J-6) ≤ 1) ∧
    (let v := nextColumns (columnSum p L) L
    let r := nextColumns v L
    let g := nextColumns r L
    HighSixteenSixthEquations ((columnSum p L) 5) (v 5) (r 5) (g 5)
      (carry (columnSum p L) (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    HighSixteenSixthProfiles ((columnSum p L) 5) (v 5) (r 5) (g 5)
      (carry (columnSum p L) (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    carry (columnSum p L) 6 = 0 ∧ carry v 6 = 1 ∧
    carry (columnSum p L) (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry (columnSum e J) (J-6) = 0 ∧ (columnSum a K) 5 = 10))) ∧
    ∃ a K e J b H,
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
      (columnSum g W 3 = 16 → columnSum b H 4 = 16 →
      W = L ∧ (∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum p L) L) L) L i =
        columnSum g W i) ∧
      columnSum b H 5 = 17 ∧
      (((columnSum e J) 5 = 15 ∧ (columnSum a K) 5 = 10 + carry (columnSum e J) (J-6) ∧
    (columnSum p L) 5 = 6 + carry (columnSum e J) (J-6) ∧ carry (columnSum e J) (J-6) ≤ 1) ∧
    (let v := nextColumns (columnSum p L) L
    let r := nextColumns v L
    let g := nextColumns r L
    HighSixteenSixthEquations ((columnSum p L) 5) (v 5) (r 5) (g 5)
      (carry (columnSum p L) (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    HighSixteenSixthProfiles ((columnSum p L) 5) (v 5) (r 5) (g 5)
      (carry (columnSum p L) (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    carry (columnSum p L) 6 = 0 ∧ carry v 6 = 1 ∧
    carry (columnSum p L) (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry (columnSum e J) (J-6) = 0 ∧ (columnSum a K) 5 = 10))) ∧ (columnSum g W 3 = 16 → columnSum b H 4 ≠ 16) := by
  have hOld := actual196000_terminal100_high_sixteen_sixth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hKeep := hOld
  obtain ⟨a, K, e, J, b, H, hWitness, hUpperGuard⟩ := hOld.2
  refine ⟨hKeep, a, K, e, J, b, H, ⟨hWitness, hUpperGuard⟩, ?_⟩
  intro hG16 hB16
  obtain ⟨hInherited, hTwoLink⟩ := hWitness
  have hOriginal := hInherited.1.1.1.1.1
  have hFifth := actual196000_terminal100_high_sixteen_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hRefined := hFifth.1.1.1.1
  have hDOne : columnSum d Z 2 = 1 := RefinedSixteenSecondOne
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hRefined.2 hG16
  have hS12 : columnSum e J 3 = 12 := AncestorSixteenTwelve
    (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H) J H
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hInherited.1.1.1.2 hDOne hG16
  have hBoundary := hInherited.1.1.1.1.2.2.2 hS12
  have hB11 := (hTwoLink hDOne).2.1
  obtain ⟨_ha, he, hb, _hHistory, _hAncestor, hAge, hH6, hJH,
    hGrowB, hMapB, _hIterB, _hWholeB, _hTail⟩ := hOriginal
  have hAgeB : 2 ≤ T - 9 := by omega
  have hLower := actual196_s12_sixteen_seventh_lower
    (T - 9) H 1 b hAgeB hH6 (by decide) hb hGrowB.2.2.1
    (by simpa only [Nat.reduceMul, Nat.reduceAdd] using hB11)
    hBoundary.1 hBoundary.2.1
  have hB6 : 13 ≤ columnSum b H 6 := hLower.2 hB16
  have hSelected := hUpperGuard hG16 hB16
  have hB17 : columnSum b H 5 = 17 := hSelected.2.2.1
  have hBackS : carry (columnSum e J) (J - 6) = 0 :=
    hSelected.2.2.2.2.2.1
  have haB : Admissible H (columnSum b H) := canonical_admissible _ _ _ hb
  have haS : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have hH7 : 7 ≤ H := width_seven_of_fourteen_seventeen
    (columnSum b H) H haB hH6 hGrowB.2.2.1 hB17
  have hJ7 : 7 ≤ J := by
    rw [hJH]
    exact Nat.le_trans hH7 (Nat.le_succ H)
  have h6J : 6 < J := Nat.lt_of_lt_of_le (by decide : 6 < 7) hJ7
  exact physical_growing_seventeen_high_sixth_impossible
    (columnSum b H) (columnSum e J) H J haB haS hH7 hJ7
    hGrowB.1 (hMapB 6 h6J) hB17 hB6 hBackS

#print axioms actual196000_terminal100_high_sixteen_b16_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenB16Excluded
