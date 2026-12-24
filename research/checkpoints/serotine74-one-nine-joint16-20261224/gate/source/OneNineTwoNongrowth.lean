import P196.Actual196NongrowthAdjacency.TwoNongrowthHead
import P196.Actual196NongrowthAdjacency.OneNineResidual
import P196.Actual196NongrowthAdjacency.OneNineNextColumn
import P196.Actual196NongrowthAdjacency.IncomingResidualFourth
import P196.Actual196NongrowthAdjacency.SuccessorPrefix16410
import P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix
import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary

/-!
The actual001000 palindrome window is excluded when only the first
postgrowth interior coefficient is9. Every canonical step belongs to the
same positive orbit. Finite-prefix congruence transports actual rows;
arbitrary coefficient-function tails are never identified.
Source-only: new imports and this consumer require native verification.
-/
namespace P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open NongrowthPrefix (thirdColumns)
open IncomingNineParity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def twoColumns (q : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (nextColumns q L) L

/-- Reuse the original finite carry/output congruence; the domain stays physical. -/
private theorem next_zero_congr (q r : Nat → Nat) (L : Nat)
    (hq : carry q L = 0) (hr : carry r L = 0)
    (heq : ∀ i, i < L → q i = r i) :
    ∀ i, i < L → nextColumns q L i = nextColumns r L i := by
  intro i hi
  simp only [nextColumns, hq, hr, if_true, columnSum, reflected]
  rw [output_congr_upto q r L heq i hi,
    output_congr_upto q r L heq (L-1-i) (by omega)]

/- Reuse the existing frozen TwoNongrowthBeforeNine private canonical
bridge verbatim, changing only the local twoColumns alias. Its applications
are the original canonical_next_no_overflow theorems, not new arithmetic. -/
private theorem canonical_second_columns (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (h0 : carry (columnSum d L) L = 0)
    (h1 : carry (nextColumns (columnSum d L) L) L = 0) :
    ∃ e, Canonical (step (step n)) e L ∧
      columnSum e L = twoColumns (columnSum d L) L := by
  let d1 := DecimalDigits.output (columnSum d L)
  let d2 := DecimalDigits.output (nextColumns (columnSum d L) L)
  have hcan1 : Canonical (step n) d1 L :=
    canonical_next_no_overflow n d L hcan h0
  have hq1 : nextColumns (columnSum d L) L = columnSum d1 L := by
    funext i
    exact if_pos h0
  have h1' : carry (columnSum d1 L) L = 0 := by
    simpa only [hq1] using h1
  have hcan2 : Canonical (step (step n)) d2 L := by
    have hh := canonical_next_no_overflow (step n) d1 L hcan1 h1'
    simpa only [← hq1] using hh
  refine ⟨d2, hcan2, ?_⟩
  funext i
  symm
  exact if_pos h1


/-- After two earlier positive orbit steps, the original001000 window
with one postgrowth interior9 cannot end in a palindrome. -/
theorem ordinary_001000_one_nine_impossible
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (twoColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (twoColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (twoColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (twoColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : nextColumns (twoColumns (columnSum d L) L) L 1 = 9) :
    ¬ Palindrome (orbit n (t+6)) := by
  intro hpal
  let q := twoColumns (columnSum d L) L
  obtain ⟨dq, hdq, hqeq⟩ := canonical_second_columns (orbit n t) d L hcan hz0 hz1
  have hpal6 : Palindrome (step (step (step (step (step (step (orbit n t))))))) := by
    simpa only [show t+6 = (((((t+1)+1)+1)+1)+1)+1 by omega, orbit] using hpal
  have hfirst : ∀ j, j < 1 → nextColumns (columnSum dq L) L (j+1) = 9 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simpa only [hqeq, Nat.zero_add] using h9
  have hb := Incoming1000NineBoundary.canonical1000_nine_boundary
    (step (step (orbit n t))) dq L hdq
    (by simpa only [hqeq] using hg)
    (by simpa only [hqeq] using h0)
    (by simpa only [hqeq] using h1)
    (by simpa only [hqeq] using h2) hpal6 1 (by decide) (by omega) hfirst
  have hQ0 : q 0 = 10 := by simpa only [hqeq] using hb.1
  have houter : nextColumns q L 0 = 1 := by simpa only [hqeq] using hb.2.1
  have hqa : Admissible L q := by
    simpa only [hqeq] using
      NormalizationBridge.canonical_admissible (step (step (orbit n t))) dq L hdq
  have hnine : ∀ i, 1 ≤ i → i ≤ 1 → nextColumns q L i = 9 := by
    intro i hi hione
    have hi1 : i = 1 := by omega
    subst i
    exact h9
  have halt := original_prefix_alternates q L 1 hqa hg (by omega) houter hnine
  have hQ1 : q 1 = 8 ∨ q 1 = 17 := by
    simpa [Alternates, EightClass] using halt 1 (by decide)
  have hhead := TwoNongrowthHead.canonical_two_nongrowth_head
    (orbit n t) d L hcan (by omega) hz0 hz1 hQ0 hQ1
  obtain ⟨e, W, he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htime := LychrelCertificates.orbit_add n (t-1) 1
  rw [show t-1+1 = t by omega] at htime
  have hcur : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← htime]
    exact hcan
  obtain ⟨hcu, hw⟩ := TwoNongrowthHead.canonical_head_predecessor_zero
    (orbit n (t-1)) e d W L he hcur hL hhead
  subst W
  let u := columnSum e L
  have cu : carry u L = 0 := hcu
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e L he
  have hcanout : Canonical (step (orbit n (t-1))) (DecimalDigits.output u) L :=
    canonical_next_no_overflow (orbit n (t-1)) e L he cu
  obtain ⟨_, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) (DecimalDigits.output u) d L L hcanout hcur
  have hUT : ∀ i, i < L → nextColumns u L i = columnSum d L i := by
    intro i hi
    simpa only [nextColumns, cu, if_true] using hcols i hi
  have cu1 : carry (nextColumns u L) L = 0 :=
    (carry_congr_upto _ _ L hUT L (Nat.le_refl L)).trans hz0
  have hUR : ∀ i, i < L →
      nextColumns (nextColumns u L) L i = nextColumns (columnSum d L) L i :=
    next_zero_congr _ _ L cu1 hz0 hUT
  have cu2 : carry (nextColumns (nextColumns u L) L) L = 0 :=
    (carry_congr_upto _ _ L hUR L (Nat.le_refl L)).trans hz1
  have hUQ : ∀ i, i < L → thirdColumns u L i = q i :=
    next_zero_congr _ _ L cu2 hz1 hUR
  have hUQ0 : thirdColumns u L 0 = 10 := (hUQ 0 (by omega)).trans hQ0
  have hUQ1 : thirdColumns u L 1 = 8 ∨ thirdColumns u L 1 = 17 := by
    rw [hUQ 1 (by omega)]
    exact hQ1
  obtain ⟨f, V, hf⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn _)
  have htime2 := LychrelCertificates.orbit_add n (t-2) 1
  rw [show t-2+1 = t-1 by omega] at htime2
  have heprev : Canonical (step (orbit n (t-2))) e L := by
    change Canonical (orbit (orbit n (t-2)) 1) e L
    rw [← htime2]
    exact he
  have hprev : u 0 = 1 → u 1 ≤ u 2 + 2 := by
    intro hu0
    exact IncomingPredecessorPrefix.canonical_output_outer_one_next_bound
      (orbit n (t-2)) f e V L hf heprev hL hu0
  have hres := OneNineResidual.three_nongrowth_prefix_residual
    u L hu hL cu cu1 cu2 hUQ0 hUQ1 hprev
  have hQ8 : q 1 = 8 := (hUQ 1 (by omega)).symm.trans hres.2.1
  have hQ18 : q 2 = 18 := (hUQ 2 (by omega)).symm.trans hres.2.2.1
  have hfour := IncomingResidualFourth.canonical1000_residual_fourth
    (step (step (orbit n t))) dq L hdq hL
    (by simpa only [hqeq] using hg)
    (by simpa only [hqeq] using h0)
    (by simpa only [hqeq] using h1)
    (by simpa only [hqeq] using h2) hpal6
    (by simpa only [hqeq] using hQ0)
    (by simpa only [hqeq] using hQ8)
    (by simpa only [hqeq] using hQ18)
  have hL6 : 6 ≤ L := hfour.1
  have hUQ3 : thirdColumns u L 3 = 0 ∨ thirdColumns u L 3 = 9 := by
    rw [hUQ 3 (by omega)]
    simpa only [hqeq] using hfour.2.2
  have hnext : 5 ≤ L → u 0 = 1 → u 1 = 6 → u 2 = 4 → u 3 = 10 → u 4 ≤ 10 := by
    intro hfive hu0 hu1 hu2 hu3
    exact SuccessorPrefix16410.canonical_output_prefix_next_le_ten
      (orbit n (t-2)) f e V L hf heprev hfive hu0 hu1 hu2 hu3
  exact OneNineNextColumn.three_nongrowth_residual_next_impossible
    u L hu hL cu cu1 cu2 hUQ0 hUQ1 hUQ3 hprev hnext

/-- All actual196 times are covered; initial times reuse the existing
verified through100 bound. Only ONE postgrowth interior9 is assumed. -/
theorem actual196_001000_one_nine_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (twoColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (twoColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (twoColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (twoColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : nextColumns (twoColumns (columnSum d L) L) L 1 = 9) :
    ¬ Palindrome (orbit 196 (t+6)) := by
  by_cases ht : 2 ≤ t
  · exact ordinary_001000_one_nine_impossible 196 t (by decide) ht d L hcan hL
      hz0 hz1 hg h0 h1 h2 h9
  · intro hpal
    exact Lychrel196.no_palindrome_through_100 (t+6) (by omega) hpal

#print axioms ordinary_001000_one_nine_impossible
#print axioms actual196_001000_one_nine_excludes_palindrome
end P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth
