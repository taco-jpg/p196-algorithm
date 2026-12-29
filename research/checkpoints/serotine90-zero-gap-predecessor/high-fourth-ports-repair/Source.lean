import P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
import P196.Direct196Nongrowth.Earlier000HighFourthPorts

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The complete supplied terminal/ancestor conclusion remains the first conjunct.
Under its existing D2=1 case, the exact U,V,R fourth symbols and inward carries
select four fifth-column lower/upper profiles on those SAME supplied rows.
The common width bound is recovered from the retained contract.
No new premise, chosen carry, ancestor witness, or parity claim. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def HighFourthFifthBounds (u v r : Nat → Nat) (g3 : Nat) : Prop :=
    (g3 = 13 ∧ 9 ≤ u 4 ∧ 9 ≤ v 4 ∧ 9 ≤ r 4) ∨
    (g3 = 14 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ r 4 ≤ 9) ∨
    (g3 = 15 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ 9 ≤ r 4) ∨
    (g3 = 16 ∧ u 4 ≤ 9 ∧ 9 ≤ v 4 ∧ r 4 ≤ 9)

private theorem fifth_sub (L : Nat) : L - 1 - 4 = L - 5 := by omega
private theorem back_zero_le (a b : Nat) (h : 0 = (a + b) / 10) :
    a ≤ 9 := by omega
private theorem back_one_ge (a b : Nat) (hb : b ≤ 1)
    (h : 1 = (a + b) / 10) : 9 ≤ a := by omega

private theorem fourth_profiles (u : Nat → Nat) (L g3 : Nat)
    (h : FourthNineResult u L g3) :
    let v := nextColumns u L
    let r := nextColumns v L
    FourthNineProfiles (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hP, _, _, _⟩
  exact hP

private theorem fifth_bounds_from_ports
    (u v r : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hL : 5 ≤ L)
    (hPorts : HighFourthPorts (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) :
    HighFourthFifthBounds u v r g3 := by
  have hi : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 5) hL
  have hU : carry u (L - 4) = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [fifth_sub] using (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hV : carry v (L - 4) = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [fifth_sub] using (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hR : carry r (L - 4) = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [fifth_sub] using (folded_carry_transition r L 4 hi hr.2.2.2.1).2
  have hx := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hz := carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)
  unfold HighFourthFifthBounds
  rcases hPorts with h13 | h14 | h15 | h16

  · rcases h13 with ⟨_, _, _, hG, hX, hY, hZ⟩
    exact Or.inl ⟨hG,
      back_one_ge (u 4) (carry u (L - 5)) hx (hX.symm.trans hU),
      back_one_ge (v 4) (carry v (L - 5)) hy (hY.symm.trans hV),
      back_one_ge (r 4) (carry r (L - 5)) hz (hZ.symm.trans hR)⟩
  · rcases h14 with ⟨_, _, _, hG, hX, hY, hZ⟩
    exact Or.inr (Or.inl ⟨hG,
      back_zero_le (u 4) (carry u (L - 5)) (hX.symm.trans hU),
      back_zero_le (v 4) (carry v (L - 5)) (hY.symm.trans hV),
      back_zero_le (r 4) (carry r (L - 5)) (hZ.symm.trans hR)⟩)
  · rcases h15 with ⟨_, _, _, hG, hX, hY, hZ⟩
    exact Or.inr (Or.inr (Or.inl ⟨hG,
      back_zero_le (u 4) (carry u (L - 5)) (hX.symm.trans hU),
      back_zero_le (v 4) (carry v (L - 5)) (hY.symm.trans hV),
      back_one_ge (r 4) (carry r (L - 5)) hz (hZ.symm.trans hR)⟩))
  · rcases h16 with ⟨_, _, _, hG, hX, hY, hZ⟩
    exact Or.inr (Or.inr (Or.inr ⟨hG,
      back_zero_le (u 4) (carry u (L - 5)) (hX.symm.trans hU),
      back_one_ge (v 4) (carry v (L - 5)) hy (hY.symm.trans hV),
      back_zero_le (r 4) (carry r (L - 5)) (hZ.symm.trans hR)⟩))

theorem actual196000_terminal100_high_fourth_ports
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
     columnSum d Z 2 = 1 →
       HighFourthPorts (u 3) (v 3) (r 3) (columnSum g W 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       HighFourthFifthBounds u v r (columnSum g W 3)) := by
  have hOld := actual196000_terminal100_high_fourth_ancestors
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hUpstream := hOld.1
  have hRefined := hUpstream.1
  have hCorrelated := hRefined.1
  have hFourth := hCorrelated.1
  have hPrior : PriorFourthContract T L W Z p g d := hFourth.1
  have hL5 : 5 ≤ L := hPrior.1.1.2.1
  have hLink : TerminalAncestorFourthLink (columnSum p L 3) (columnSum g W 3)
      (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2) :=
    hUpstream.2
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hUFlat : carry u L = 0 := hcU
  have hVFlat : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hUFlat, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have hP : FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    fourth_profiles u L (columnSum g W 3) hPrior.2
  refine ⟨hOld, ?_⟩
  dsimp only
  intro hDOne
  have hMatch := (hLink.2.2.2 hDOne).2.2
  have hPorts := selected_high_fourth_ports
    (u 3) (v 3) (r 3) (columnSum g W 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hP hMatch
  exact ⟨hPorts.2.2, fifth_bounds_from_ports u v r L (columnSum g W 3)
    hu hv hr hL5 hPorts.2.2⟩

#print axioms actual196000_terminal100_high_fourth_ports
end P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
