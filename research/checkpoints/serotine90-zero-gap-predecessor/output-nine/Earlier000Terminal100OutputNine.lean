import P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
import P196.Direct196Nongrowth.Earlier000FourthOutputNine
import P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The complete high-ancestor result and its full22-input interface are retained.
The SAME supplied p/g/d rows select exact G3=9 inward profiles and terminal
coordinates. The condition G3=9 occurs only inside the conclusion; no new premise
or replacement canonical witness is introduced. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100OutputNine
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000FourthOutputNine
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar

theorem actual196000_terminal100_output_nine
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
    (((((PriorFourthContract T L W Z p g d ∧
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
     let q := columnSum g W
     let e := nextColumns q W
     let b := nextColumns e (W + 1)
     q 3 = 9 →
       OutputNineProfiles (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       ((carry q (W - 4) = 0 ∧ carry q (W - 3) = 0 ∧
         carry e (W - 3) = 1 ∧ carry b (W - 3) = 1 ∧
         columnSum d Z 2 = 9 ∧ columnSum d Z 3 = 9) ∨
        (carry q (W - 4) = 1 ∧ carry q (W - 3) = 1 ∧
         columnSum d Z 2 = 0 ∧
         columnSum d Z 3 = 2 * carry e (W - 3) + carry b (W - 3) ∧
         2 * carry e (W - 3) + carry b (W - 3) ≤ 3))) := by
  have hOld := actual196000_terminal100_high_fourth_ancestors
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hFull := hOld.1.1
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let q := columnSum g W
  let e := nextColumns q W
  let b := nextColumns e (W + 1)
  have hProfile : FourthNineProfiles (u 3) (v 3) (r 3) (q 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
    rcases hFull.1.1.1.2 with ⟨_, _, _, _, _, _, _, _, hP, _, _, _⟩
    exact hP
  have hMap : ActualTerminalFourthMap g d W Z := hFull.1.1.2.1
  change carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    terminalFourthValues (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3) at hMap
  have hq : Admissible W q := canonical_admissible _ _ _ hg
  have hqGrow : carry q W = 1 := hcG
  have hqWidth : nextWidth q W = W + 1 := by
    simp only [nextWidth, hqGrow, Nat.one_ne_zero, if_false]
  have he : Admissible (W + 1) e := by
    simpa only [hqWidth] using admissible_next q W hq
  have hb : Admissible (nextWidth e (W + 1)) b := admissible_next e (W + 1) he
  have hx : carry q (W - 4) ≤ 1 :=
    carry_bounded q W hq.2.2.1 (W - 4) (by omega)
  have hy : carry e (W - 3) ≤ 1 :=
    carry_bounded e (W + 1) he.2.2.1 (W - 3) (by omega)
  have hIndexB : W - 3 ≤ nextWidth e (W + 1) := by
    unfold nextWidth
    split <;> omega
  have hz : carry b (W - 3) ≤ 1 :=
    carry_bounded b (nextWidth e (W + 1)) hb.2.2.1 (W - 3) hIndexB
  refine ⟨hOld, ?_⟩
  intro hNine
  change q 3 = 9 at hNine
  rw [hNine] at hProfile
  have hProfiles := (fourth_output_nine_profiles (u 3) (v 3) (r 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hProfile).2
  have hH := hMap.1
  have hPair := hMap.2
  rw [hNine] at hH hPair
  have hLow : (terminalFourthValues 9 (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3))).1 ≤ 9 := by
    rw [hPair]
    exact hD2
  have hCoordinates := terminal_output_nine_coordinates
    (carry q (W - 4)) (carry e (W - 3)) (carry b (W - 3)) hx hy hz hLow
  refine ⟨hProfiles, ?_⟩
  rcases hCoordinates with ⟨hx0, hy1, hz1, hOutput⟩ | ⟨hx1, hOutput, hBound⟩
  · have hPair' : (columnSum d Z 2, columnSum d Z 3) = (9, 9) :=
      hPair.symm.trans hOutput
    have hH0 : carry q (W - 3) = 0 := by
      simpa only [hx0, Nat.reduceAdd, Nat.reduceDiv] using hH
    exact Or.inl ⟨hx0, hH0, hy1, hz1,
      congrArg Prod.fst hPair', congrArg Prod.snd hPair'⟩
  · have hPair' : (columnSum d Z 2, columnSum d Z 3) =
        (0, 2 * carry e (W - 3) + carry b (W - 3)) :=
      hPair.symm.trans hOutput
    have hH1 : carry q (W - 3) = 1 := by
      simpa only [hx1, Nat.reduceAdd, Nat.reduceDiv] using hH
    exact Or.inr ⟨hx1, hH1, congrArg Prod.fst hPair',
      congrArg Prod.snd hPair', hBound⟩

#print axioms actual196000_terminal100_output_nine
end P196.Direct196Nongrowth.Earlier000Terminal100OutputNine
