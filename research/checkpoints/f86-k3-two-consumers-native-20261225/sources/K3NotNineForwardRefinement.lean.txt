import P196.Direct196Nongrowth.K3NotNineHeadRefinement
import P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix

/-! SOURCE_ONLY_UNCOMPILED.
Join the accepted original outer-eleven forward theorem to exactly those
full K3_NOT_NINE tuples whose SAME postgrowth head is2,4.
The other23 head tuples retain their complete original premises. -/
namespace Direct196Nongrowth.K3NotNineForwardRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees (q r : Nat → Nat) (L : Nat)
    (he : ∀ i, i < L → q i = r i)
    (hq : carry q L = 0) (hr : carry r L = 0) :
    ∀ i, i < L → nextColumns q L i = nextColumns r L i := by
  intro i hi
  simp only [nextColumns, hq, hr, if_true, columnSum, reflected]
  rw [output_congr_upto q r L he i hi,
    output_congr_upto q r L he (L - 1 - i) (by omega)]

private theorem same_run_outer11_forward
    (t L W : Nat) (d e g : Nat → Nat)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hG0 : columnSum g W 0 = 11)
    (hG1 : columnSum g W 1 = 2 ∨ columnSum g W 1 = 11) :
    (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9 := by
  let G := columnSum g W
  let S := nextColumns G W
  let E := columnSum e L
  have hp := hfull.previous.original.entry.full.profiled
  have run := hp.run
  obtain ⟨a, A, ha, hA, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 3)
  have hWA : W = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t - 3)) g a W A hg ha).1
  have hW : 3 ≤ W := by omega
  have hWL := hfull.previous.original.entry.incoming_width
  have hL : 4 ≤ L := by omega
  have hin : ∀ i, i < L → S i = E i := hfull.previous.original.entry.incoming_columns
  obtain ⟨hE0, hE1', _, _⟩ := run.literal_carries t L 3 d e
  have hE1 : carry (nextColumns E L) L = 0 := hE1' (by decide)
  have hS0 : carry S L = 0 := (carry_congr_upto S E L hin L (Nat.le_refl L)).trans hE0
  have hnext := next_agrees S E L hin hS0 hE0
  have hS1 : carry (nextColumns S L) L = 0 :=
    (carry_congr_upto (nextColumns S L) (nextColumns E L) L
      hnext L (Nat.le_refl L)).trans hE1
  have hsecond := next_agrees (nextColumns S L) (nextColumns E L) L hnext hS1 hE1
  have hsmall : ∀ i, i < L → nextColumns (nextColumns S L) L i ≤ 9 := by
    intro i hi
    rw [hsecond i hi]
    simpa only [iterPairs, nextWidth, hE0, if_true] using hp.final_low i hi
  have hcanG := NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
  have hf := whole_word_third G W hcanG hW hgrow
    (by simpa only [hWL] using hS0)
    (by simpa only [hWL] using hS1)
    (by simpa only [hWL] using hsmall) hG0 hG1
  exact ⟨hf.1, (hin 2 (by omega)).symm.trans hf.2.2.2⟩

/-- Exhaustive full-leaf refinement. The incoming Q1 alternatives used by
the accepted forward theorem are DERIVED from the SAME25-head classification.
Every complement remains represented by the first conjunct. -/
theorem full_leaf_forward_refinement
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
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) := by
  have hcases := full_leaf_head_cases t L W d e g ht hcan hfirst hpal
    hfinal hlow hg hgrow hlater hfull hnine
  refine ⟨hcases, ?_⟩
  intro he0 he1
  have hG : columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 2 ∨ columnSum g W 1 = 11) := by
    unfold HeadCases at hcases
    omega
  exact same_run_outer11_forward t L W d e g hg hgrow hfull hG.1 hG.2

#print axioms full_leaf_forward_refinement
end Direct196Nongrowth.K3NotNineForwardRefinement
