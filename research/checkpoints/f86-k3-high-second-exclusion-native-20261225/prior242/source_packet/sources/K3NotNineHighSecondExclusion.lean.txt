import P196.Direct196Nongrowth.K3NotNineHighSecondAncestry
import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

/-! SOURCE_ONLY_UNCOMPILED.
This caller retains the complete original eleven-premise K3_NOT_NINE leaf.
The original owner92 residual is reused at the SAME actual time t-6,
with its fixed active width, seven literal carries, 和 final palindrome.
Only the four saved outer11/second>=11 head alternatives are removed.
The other21 necessary alternatives do not assert reachability.
-/
namespace Direct196Nongrowth.K3NotNineHighSecondExclusion

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineHighSecondAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The original grouped head predicate with exactly four alternatives
removed: (11,11,2,4,9), (11,12,2,5,9), (11,13,2,6,9), (11,14,2,7,9).
The coordinate order is (G0,G1,E0,E1,D0). -/
def HeadCases21 (a b x z y : Nat) : Prop :=
  (a = 10 ∧ x = 1 ∧
    ((y = 4 ∧
      ((b = 0 ∧ z = 1) ∨ ((b = 1 ∨ b = 10) ∧ z = 2) ∨
        (b = 9 ∧ (z = 0 ∨ z = 1)))) ∨
     (y = 5 ∧
      (((b = 3 ∨ b = 12) ∧ z = 4) ∨
       ((b = 4 ∨ b = 13) ∧ z = 5) ∨
       ((b = 5 ∨ b = 14) ∧ z = 6) ∨
       ((b = 6 ∨ b = 15) ∧ z = 7))) ∨
     (b = 18 ∧ z = 10 ∧ y = 6))) ∨
  (a = 11 ∧ x = 2 ∧
    ((y = 8 ∧
      ((b = 0 ∧ z = 2) ∨ (b = 9 ∧ (z = 1 ∨ z = 2)))) ∨
     (y = 9 ∧
      ((b = 2 ∧ z = 4) ∨
       (b = 3 ∧ z = 5) ∨
       (b = 4 ∧ z = 6) ∨
       (b = 5 ∧ z = 7)))))

private theorem head_cases_twenty_one
    (a b x z y : Nat)
    (h : HeadCases a b x z y)
    (hnot : ¬ (a = 11 ∧ 11 ≤ b)) :
    HeadCases21 a b x z y := by
  unfold HeadCases at h
  unfold HeadCases21
  rcases h with h10 | ⟨ha, hx, hrest⟩
  · exact Or.inl h10
  · refine Or.inr ⟨ha, hx, ?_⟩
    rcases hrest with h8 | ⟨hy, h9⟩
    · exact Or.inl h8
    · refine Or.inr ⟨hy, ?_⟩
      rcases h9 with h2 | h3 | h4 | h5
      · rcases h2 with ⟨hb, hz⟩
        rcases hb with hb | hb
        · exact Or.inl ⟨hb, hz⟩
        · exact False.elim (hnot ⟨ha, by omega⟩)
      · rcases h3 with ⟨hb, hz⟩
        rcases hb with hb | hb
        · exact Or.inr (Or.inl ⟨hb, hz⟩)
        · exact False.elim (hnot ⟨ha, by omega⟩)
      · rcases h4 with ⟨hb, hz⟩
        rcases hb with hb | hb
        · exact Or.inr (Or.inr (Or.inl ⟨hb, hz⟩))
        · exact False.elim (hnot ⟨ha, by omega⟩)
      · rcases h5 with ⟨hb, hz⟩
        rcases hb with hb | hb
        · exact Or.inr (Or.inr (Or.inr ⟨hb, hz⟩))
        · exact False.elim (hnot ⟨ha, by omega⟩)

#check head_cases_twenty_one

/-- Transport one literal symbolic update through the SAME actual orbit.
Only active-column agreement is used; no infinite-tail equality is needed. -/
private theorem next_actual_zero
    (t j K : Nat) (f q : Nat → Nat)
    (hf : Canonical (orbit 196 j) f K)
    (hrep : ∀ i, i < K → columnSum f K i = q i)
    (hjlo : t - 3 < j + 1)
    (hjhi : j + 1 ≤ t)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (d : Nat → Nat) (L : Nat), Canonical (orbit 196 s) d L →
        carry (columnSum d L) L = 0) :
    ∃ fnext,
      Canonical (orbit 196 (j + 1)) fnext (nextWidth q K) ∧
      (∀ i, i < nextWidth q K →
        columnSum fnext (nextWidth q K) i = nextColumns q K i) ∧
      carry (nextColumns q K) (nextWidth q K) = 0 := by
  obtain ⟨fnext, hnext, hcols⟩ :=
    representation_next (orbit 196 j) f q K hf hrep
  have hactual :
      Canonical (orbit 196 (j + 1)) fnext (nextWidth q K) := by
    change Canonical (step (orbit 196 j)) fnext (nextWidth q K)
    exact hnext
  have hz := hlater (j + 1) hjlo hjhi fnext (nextWidth q K) hactual
  have hc := carry_congr_upto
    (columnSum fnext (nextWidth q K)) (nextColumns q K)
    (nextWidth q K) hcols (nextWidth q K) (Nat.le_refl _)
  exact ⟨fnext, hactual, hcols, hc.symm.trans hz⟩

#check next_actual_zero

/-- All eleven original premises remain on the SAME tuple.
The accepted actual196 residual removes the four high-second head cases;
the original head predicate 和 original forward consequence are retained. -/
theorem full_leaf_twenty_one_head_cases
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ¬ (columnSum g W 0 = 11 ∧ 11 ≤ columnSum g W 1) ∧
    HeadCases21 (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) := by
  obtain ⟨hheads, hforward, hancestry⟩ :=
    full_leaf_high_second_ancestry t L W d e g
      ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  have hnot : ¬ (columnSum g W 0 = 11 ∧ 11 ≤ columnSum g W 1) := by
    rintro ⟨hG0, hG1⟩
    obtain ⟨p, P, u, hp, hpgrow, hphead, hu, hWP, hUhead,
      hUz, hTz, hRz, hagree⟩ := hancestry ⟨hG0, hG1⟩
    obtain ⟨v, V, hv, hVlower, _⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t - 6)
    have hWV : W = V :=
      (DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t - 6)) u v W V hu hv).1
    have hW : 3 ≤ W := by omega
    let U : Nat → Nat := columnSum u W
    let S : Nat → Nat :=
      P196.Actual196NongrowthAdjacency.OuterElevenSupport.Q U W
    have hSg : ∀ i, i < W → S i = columnSum g W i := hagree
    have hS0 : S 0 = 11 := (hSg 0 (by omega)).trans hG0
    have hScarry : carry S W = 1 :=
      (carry_congr_upto S (columnSum g W) W hSg W (Nat.le_refl _)).trans hgrow
    have hwidth0 : nextWidth S W = W + 1 := by
      unfold nextWidth
      rw [hScarry]
      rfl
    obtain ⟨f0, hf0, hrep0, hzero0⟩ :=
      next_actual_zero t (t - 3) W g S hg
        (fun i hi => (hSg i hi).symm) (by omega) (by omega) hlater
    rw [hwidth0] at hf0 hrep0 hzero0
    let V0 : Nat → Nat := nextColumns S W
    have hz0 : carry V0 (W + 1) = 0 := hzero0
    have hwidth1 : nextWidth V0 (W + 1) = W + 1 := by
      unfold nextWidth
      rw [hz0]
      rfl
    obtain ⟨f1, hf1, hrep1, hzero1⟩ :=
      next_actual_zero t (t - 3 + 1) (W + 1) f0 V0 hf0
        hrep0 (by omega) (by omega) hlater
    rw [hwidth1] at hf1 hrep1 hzero1
    let V1 : Nat → Nat := nextColumns V0 (W + 1)
    have hz1 : carry V1 (W + 1) = 0 := hzero1
    have hwidth2 : nextWidth V1 (W + 1) = W + 1 := by
      unfold nextWidth
      rw [hz1]
      rfl
    obtain ⟨f2, hf2, hrep2, hzero2⟩ :=
      next_actual_zero t (t - 3 + 1 + 1) (W + 1) f1 V1 hf1
        hrep1 (by omega) (by omega) hlater
    rw [hwidth2] at hf2 hrep2 hzero2
    let V2 : Nat → Nat := nextColumns V1 (W + 1)
    have hz2 : carry V2 (W + 1) = 0 := hzero2
    have hpal7 : Palindrome (orbit 196 (t - 6 + 7)) := by
      rw [show t - 6 + 7 = t + 1 by omega]
      exact hpal
    have hres :=
      P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual.actual196_0001000_residual
        (t - 6) (by omega) u W hu hW hUz hTz hRz hS0 hScarry
        hz0 hz1 hz2 hpal7
    have hGsmall :
        columnSum g W 1 = 0 ∨ columnSum g W 1 = 2 ∨ columnSum g W 1 = 9 := by
      rcases hres with hzero | htwo | hnine
      · exact Or.inl ((hSg 1 (by omega)).symm.trans hzero.1)
      · exact Or.inr (Or.inl ((hSg 1 (by omega)).symm.trans htwo.1))
      · exact Or.inr (Or.inr ((hSg 1 (by omega)).symm.trans hnine))
    rcases hGsmall with hzero | htwo | hnine
    all_goals omega
  exact ⟨hheads, hforward, hnot,
    head_cases_twenty_one _ _ _ _ _ hheads hnot⟩

#print axioms full_leaf_twenty_one_head_cases
end Direct196Nongrowth.K3NotNineHighSecondExclusion

