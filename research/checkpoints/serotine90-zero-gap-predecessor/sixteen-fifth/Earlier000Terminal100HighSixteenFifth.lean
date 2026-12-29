import P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
import P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The entire full22 supplied terminal/ancestor result is retained.
G3=16 derives D2=1 and the SAME S3=12 ancestor branch, then U4>=5.
All new fifth profiles use the SAME U,V,R rows and canonical G4 map.
No new premise, independently chosen carry, or fifth terminal bound. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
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
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem refined_sixteen_second_one (g h d1 d2 : Nat)
    (hRef : RefinedFourthScalars g h d1 d2) (hG : g = 16) : d2 = 1 := by
  rcases hRef with hLow | hZero | hOne
  · rcases hLow.2.2.2 with hg | hg | hg | hg | hg <;> omega
  · rcases hZero.2.2.2 with hg | hg | hg <;> omega
  · exact hOne.2.2.1

private theorem ancestor_sixteen_twelve
    (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat)
    (hLink : TerminalHighAncestorLink s q u b J H g3 h d1 d2)
    (hDOne : d2 = 1) (hG16 : g3 = 16) : s 3 = 12 := by
  rcases (hLink hDOne).2.2 with h13 | hLarge
  · have hBad := h13.2.2.2.1
    omega
  · exact hLarge.1

theorem actual196000_terminal100_high_sixteen_fifth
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
     columnSum g W 3 = 16 →
       5 ≤ u 4 ∧
       HighSixteenFifthResult (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))) := by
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
  intro hG16
  have hDOne : columnSum d Z 2 = 1 := refined_sixteen_second_one
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hRefined.2 hG16
  obtain ⟨a, K, e, J, b, H, hWitness, hLink⟩ := hBase.2.2
  have hOriginal := hWitness.1
  have ha : Canonical (orbit 196 (T - 7)) a K := hOriginal.1
  have he : Canonical (orbit 196 (T - 8)) e J := hOriginal.2.1
  have hHistory : AncestorHistory (columnSum e J) (columnSum a K) u J K L :=
    hOriginal.2.2.2.1
  have hAncestor : AncestorFourthResult (columnSum e J) (columnSum a K) u J K :=
    hOriginal.2.2.2.2.1
  have hTwelve : columnSum e J 3 = 12 := ancestor_sixteen_twelve
    (columnSum e J) (columnSum a K) u (columnSum b H) J H
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hLink hDOne hG16
  have hs : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hLower : 5 ≤ u 4 :=
    (physical_twelve_fourth_lower_five
      (columnSum e J) (columnSum a K) u J K L hs hq hHistory hAncestor hTwelve).2.2.2
  have hFull16 : FourthNineResult u L 16 := by
    simpa only [hG16] using hPrior.2
  have hPorts16 : HighFourthPorts (u 3) (v 3) (r 3) 16
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
    simpa only [hG16] using (hOld.2 hDOne).1
  have hPhysical := physical_high_sixteen_fifth_profiles
    u L hu hL5 hcU hcV hcR hFull16 hPorts16 hLower
  have hRaw : HighSixteenFifthResult (u 4) (v 4) (r 4) (rawG 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) :=
    hPhysical.2.2.2
  have hParents := hPrior.1.1.1
  have hWidth : W = L := hParents.1.1
  have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 5) hL5
  have h4W : 4 < W := by
    simpa only [hWidth] using h4L
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry (nextColumns u L) L = 0 := hcV
  have hRFlat : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hMap4 : rawG 4 = columnSum g W 4 := by
    have h := hParents.1.2.1 4 h4W
    change (iterPairs u L 3).2 4 = columnSum g W 4 at h
    simpa only [iterPairs, nextWidth, hUFlat, hVFlat, hRFlat, if_true] using h
  rw [hMap4] at hRaw
  exact ⟨hLower, hRaw⟩

#print axioms actual196000_terminal100_high_sixteen_fifth
end P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
