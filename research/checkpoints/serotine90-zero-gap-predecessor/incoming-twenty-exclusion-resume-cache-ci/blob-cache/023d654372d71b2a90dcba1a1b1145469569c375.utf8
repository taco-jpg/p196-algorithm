import P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
import P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The entire supplied full22 terminal/ancestor result remains the first conjunct.
On its existing D2=1 case, G3=14 would force U4<=1 and U4>=4 on the SAME
canonical U row and the SAME retained growing Q predecessor. No new premise,
ancestor witness, row occurrence, terminal fifth bound, or parity claim. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100HighFourteenExcluded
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
open P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem ancestor_third_four
    (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat)
    (hLink : TerminalHighAncestorLink s q u b J H g3 h d1 d2)
    (hDOne : d2 = 1) (hG14 : g3 = 14) :
    q 3 = 4 := by
  have hCases := (hLink hDOne).2.2
  rcases hCases with h13 | hLarge
  · have hBad := h13.2.2.2.1
    omega
  · exact hLarge.2.1

private theorem small_large_absurd (a : Nat)
    (hSmall : a ≤ 1) (hLarge : 4 ≤ a) : False := by omega

theorem actual196000_terminal100_high_fourteen_excluded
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
    (columnSum d Z 2 = 1 → columnSum g W 3 ≠ 14) := by
  have hOld := actual196000_terminal100_high_fourth_ports
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hBase := hOld.1
  have hUpstream := hBase.1
  have hRefined := hUpstream.1
  have hCorrelated := hRefined.1
  have hFourth := hCorrelated.1
  have hPrior : PriorFourthContract T L W Z p g d := hFourth.1
  have hL5 : 5 ≤ L := hPrior.1.1.2.1
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  refine ⟨hOld, ?_⟩
  intro hDOne hG14
  have hPorts := hOld.2 hDOne
  have hFull14 : FourthNineResult u L 14 := by
    simpa only [hG14] using hPrior.2
  have hPorts14 : HighFourthPorts (u 3) (v 3) (r 3) 14
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
    simpa only [hG14] using hPorts.1
  have hSmall := physical_high_fourteen_fifth_small
    u L hu hL5 hcU hcV hFull14 hPorts14
  obtain ⟨a, K, e, J, b, H, hWitness, hLink⟩ := hBase.2.2
  have hOriginal := hWitness.1
  have ha : Canonical (orbit 196 (T - 7)) a K := hOriginal.1
  have hHistory : AncestorHistory (columnSum e J) (columnSum a K) u J K L :=
    hOriginal.2.2.2.1
  have hAncestor : AncestorFourthResult (columnSum e J) (columnSum a K) u J K :=
    hOriginal.2.2.2.2.1
  have hQ3 : columnSum a K 3 = 4 := ancestor_third_four
    (columnSum e J) (columnSum a K) u (columnSum b H) J H
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hLink hDOne hG14
  obtain ⟨_, _, _, hKJ, hMapQ, _, _, _, hQContract, _⟩ := hHistory
  have hK5 : 5 ≤ K := by
    rw [hKJ]
    exact Nat.le_trans (by decide : 5 ≤ 7) hAncestor.1
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hLowerRaw := growing_fourth_lower_of_third_four
    (columnSum a K) K hq hK5 hQContract.1 hQ3
  have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 5) hL5
  have hLower : 4 ≤ u 4 := by
    simpa only [hMapQ 4 h4L] using hLowerRaw
  exact small_large_absurd (u 4) hSmall.2.2.1 hLower

#print axioms actual196000_terminal100_high_fourteen_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100HighFourteenExcluded
