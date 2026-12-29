import P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
import P196.Direct196Nongrowth.Earlier000FifteenFifth
import P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Retain the original full22 parent. Its G3=15 branch forces SAME U4=9,
V4=9,R4=18, reverse U/V carries5=0 and actual G4 in{17,18}.
The earlier U4=4 alternative is excluded through the SAME S->Q->U map.
No additional actual input, age, width or fifth-column bound. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem refined_fifteen_second_one (g h d1 d2 : Nat)
    (hRef : RefinedFourthScalars g h d1 d2) (hG : g = 15) : d2 = 1 := by
  rcases hRef with hLow | hZero | hOne
  · rcases hLow.2.2.2 with hg | hg | hg | hg | hg <;> omega
  · rcases hZero.2.2.2 with hg | hg | hg <;> omega
  · exact hOne.2.2.1

theorem actual196000_terminal100_fifteen_fifth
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
    ((((((PriorFourthContract T L W Z p g d ∧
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
       (columnSum g W 4 = 17 ∨ columnSum g W 4 = 18)) := by
  have hOld := actual196000_terminal100_high_fourth_ports
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := nextColumns r L
  have hBase := hOld.1
  have hRefined := hBase.1.1
  have hPrior : PriorFourthContract T L W Z p g d := hRefined.1.1.1
  have hL5 : 5 ≤ L := hPrior.1.1.2.1
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  refine ⟨hOld, ?_⟩
  intro hG15
  have hDOne : columnSum d Z 2 = 1 := refined_fifteen_second_one
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hRefined.2 hG15
  have hFourth15 : FourthNineResult u L 15 := by
    simpa only [hG15] using hPrior.2
  have hPorts15 : HighFourthPorts (u 3) (v 3) (r 3) 15
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
    simpa only [hG15] using (hOld.2 hDOne).1
  obtain ⟨a, K, e, J, b, H, hWitness, hLink⟩ := hBase.2.2
  have hOriginal := hWitness.1
  have ha : Canonical (orbit 196 (T - 7)) a K := hOriginal.1
  have he : Canonical (orbit 196 (T - 8)) e J := hOriginal.2.1
  have hHistory : AncestorHistory (columnSum e J) (columnSum a K) u J K L :=
    hOriginal.2.2.2.1
  have hAncestor : AncestorFourthResult (columnSum e J) (columnSum a K) u J K :=
    hOriginal.2.2.2.2.1
  have hS12 : columnSum e J 3 = 12 := by
    rcases (hLink hDOne).2.2 with h13 | hHigh
    · have hBad := h13.2.2.2.1
      omega
    · exact hHigh.1
  have hs : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hLower := physical_twelve_fourth_lower_five
    (columnSum e J) (columnSum a K) u J K L hs hq hHistory hAncestor hS12
  have hMin5 : 5 ≤ u 4 := hLower.2.2.2
  have hMin4 : 4 ≤ u 4 := Nat.le_trans (by decide : 4 ≤ 5) hMin5
  have hPhysical := physical000_fifteen_fifth_profile
    u L hu hL5 hcU hcV hcR hFourth15 hPorts15 hMin4
  have hEq : FifteenFifthEquations (u 4) (v 4) (r 4) (rawG 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) := hPhysical.2.2.1
  have hProfile : FifteenFifthProfile (u 4) (v 4) (r 4) (rawG 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) := hPhysical.2.2.2
  have hParents := hPrior.1.1.1
  have hWidth : W = L := hParents.1.1
  have hW5 : 5 ≤ W := by simpa only [hWidth] using hL5
  have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hW5
  have hMap4 : rawG 4 = columnSum g W 4 := by
    have h := hParents.1.2.1 4 h4W
    change (iterPairs u L 3).2 4 = columnSum g W 4 at h
    simpa only [iterPairs, nextWidth, hcU, hcV, hcR, if_true] using h
  rw [hMap4] at hEq hProfile
  rcases hProfile with ⟨hUCase, hV4, hR4, hX0, hY0, hG4, hGCase⟩
  have hU4 : u 4 = 9 := by rcases hUCase with h4 | h9 <;> omega
  exact ⟨hEq, hU4, hV4, hR4, hX0, hY0, hG4, hGCase⟩

#print axioms actual196000_terminal100_fifteen_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
