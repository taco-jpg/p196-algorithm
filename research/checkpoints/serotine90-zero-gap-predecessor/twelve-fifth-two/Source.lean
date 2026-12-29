import P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthThree
import P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta

/-! SOURCE_ONLY_UNCOMPILED. The complete full22 Three parent and SAME six-witness chain are retained. The actual S12 zero-theta theorem excludes B4=14 on the SAME b, leaving two fully matched profiles. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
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

def TwelveFifthTwoProfiles (s q u b x y : Nat) : Prop :=
    (u = 6 ∧ q = 11 ∧ s = 5 ∧ b = 15 ∧ x = 0 ∧ y = 1) ∨
    (u = 9 ∧ q = 14 ∧ s = 6 ∧ b = 16 ∧ x = 1 ∧ y = 1)

def TwelveFifthTwoAncestorLink
    (s q u b : Nat → Nat) (J K g3 d2 : Nat) : Prop :=
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧ b 4 ≠ 14 ∧
    TwelveFifthTwoProfiles (s 4) (q 4) (u 4) (b 4)
      (carry s (J - 5)) (carry q (K - 4)) ∧
    (b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∧
    (b 4 = 15 → g3 = 16)

private theorem remove_fourteen_profile
    (s q u b x y : Nat)
    (hThree : TwelveFifthThreeProfiles s q u x y)
    (hMatch : b = s + 10) (hNe : b ≠ 14) :
    TwelveFifthTwoProfiles s q u b x y := by
  rcases hThree with h14 | h15 | h16
  · have hs := h14.2.2.1
    exact False.elim (hNe (by omega))
  · have hs := h15.2.2.1
    exact Or.inl ⟨h15.1, h15.2.1, hs, (by omega),
      h15.2.2.2.1, h15.2.2.2.2⟩
  · have hs := h16.2.2.1
    exact Or.inr ⟨h16.1, h16.2.1, hs, (by omega),
      h16.2.2.2.1, h16.2.2.2.2⟩

theorem actual196000_terminal100_twelve_fifth_two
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
    ((((((((((PriorFourthContract T L W Z p g d ∧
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
        (columnSum p L) (columnSum b H) J K (columnSum g W 3) (columnSum d Z 2)) := by
  have hOld := actual196000_terminal100_twelve_fifth_three
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  obtain ⟨a, K, e, J, b, H, hInherited, hThreeLink⟩ := hOld.2
  refine ⟨hOld, a, K, e, J, b, H, ⟨hInherited, hThreeLink⟩, ?_⟩
  intro hDOne
  have hThree := hThreeLink hDOne
  have hCase := hThree.1
  have hSixWitness := hInherited.1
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
  have hCut := actual196_s12_fifth_zero_theta
    (T - 9) H 1 b hAgeB hH6 (by decide) hb hGrowingB.2.2.1
    (by simpa only [Nat.reduceMul, Nat.reduceAdd] using hThree.2.1)
    hBoundary.1 hBoundary.2.1
  have hSix := hSixWitness.2 hCase
  have hTwo := remove_fourteen_profile
    (columnSum e J 4) (columnSum a K 4) (columnSum p L 4) (columnSum b H 4)
    (carry (columnSum e J) (J - 5)) (carry (columnSum a K) (K - 4))
    hThree.2.2.2.2.1 hSix.2.1 hCut.2.1
  have hValues : columnSum b H 4 = 15 ∨ columnSum b H 4 = 16 := by
    rcases hThree.2.2.2.2.2.1 with h14 | h15 | h16
    · exact False.elim (hCut.2.1 h14)
    · exact Or.inl h15
    · exact Or.inr h16
  have hFifteenOnly : columnSum b H 4 = 15 → columnSum g W 3 = 16 := by
    intro hb15
    rcases hCase with h15 | h16
    · have hb16 := (hThree.2.2.2.2.2.2 h15).2.2.2.1
      omega
    · exact h16
  exact ⟨hCase, hThree.2.1, hThree.2.2.1, hThree.2.2.2.1,
    hCut.2.1, hTwo, hValues, hThree.2.2.2.2.2.2, hFifteenOnly⟩

#print axioms actual196000_terminal100_twelve_fifth_two
end P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
