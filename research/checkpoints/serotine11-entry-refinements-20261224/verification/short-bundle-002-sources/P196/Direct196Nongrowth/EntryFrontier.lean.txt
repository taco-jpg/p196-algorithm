import P196.Direct196Nongrowth.FullProfiledFrontier
import P196.Direct196Nongrowth.FourEntryPrefix
import P196.Direct196History100.Criterion
import P196Research13.BNonfullMinimumWidth

/-!
The complete first-hit frontier with the actual incoming overflow attached
to the SAME selected nongrowth block. Its physical output agrees at every
column with the canonical start e,L. The two-addition branch consumes the
accepted original-source 100 criterion, including its actual carry ports.
The four-addition branch retains the checked outer and conditional prefix
restrictions. The final-overflow branch consumes the accepted exclusion of
both complete A and complete B, together with the accepted exclusion of
the minimum nonfull B width; only the stricter nonfull alternatives remain.
No remaining branch is asserted to occur or to be excluded.
-/
namespace Direct196Nongrowth.EntryFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Direct196Overflow
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FullProfiledFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The supplied actual overflow source feeds this exact canonical start.
Canonical uniqueness fixes the width and all physical output columns. -/
theorem incoming_overflow_binding (t L k W : Nat) (d e g : Nat → Nat)
    (hrun : NongrowthRun t L k d e)
    (hg : Canonical (orbit 196 (t - k)) g W)
    (hov : carry (columnSum g W) W = 1) :
    W + 1 = L ∧
      ∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i := by
  have hnext := canonical_next_overflow (orbit 196 (t - k)) g W hg hov
  change Canonical (orbit 196 (t - k + 1))
    (extended (columnSum g W) W) (W + 1) at hnext
  obtain ⟨hW, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hrun.start
  rw [hW] at hdigits
  refine ⟨hW, ?_⟩
  intro i hi
  simp only [nextColumns, hov, Nat.one_ne_zero, if_false]
  rw [hW]
  simp only [columnSum, reflected]
  rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]

/-- The later actual zero-carry sources give the literal 100 clock of the
supplied incoming word. No independent intermediate word is selected. -/
private theorem two_incoming_carries (t W : Nat) (g : Nat → Nat)
    (ht : 2 ≤ t) (hg : Canonical (orbit 196 (t - 2)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 2 < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) :
    carry (nextColumns (columnSum g W) W) (W + 1) = 0 ∧
      carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) = 0 := by
  let q := columnSum g W
  let r := nextColumns q W
  have hr : r = columnSum (extended q W) (W + 1) :=
    Direct196History100.overflow_eq_columns q W hov
  have hcan1 : Canonical (orbit 196 (t - 2 + 1)) (extended q W) (W + 1) :=
    canonical_next_overflow (orbit 196 (t - 2)) g W hg hov
  have hc1' : carry (columnSum (extended q W) (W + 1)) (W + 1) = 0 :=
    hlater (t - 2 + 1) (by omega) (by omega) (extended q W) (W + 1) hcan1
  have hc1 : carry r (W + 1) = 0 := by
    rw [hr]
    exact hc1'
  have hcan2 : Canonical (orbit 196 (t - 2 + 1 + 1)) (output r) (W + 1) := by
    have h := canonical_next_no_overflow (orbit 196 (t - 2 + 1))
      (extended q W) (W + 1) hcan1 hc1'
    rw [← hr] at h
    exact h
  have hsecond : nextColumns r (W + 1) = columnSum (output r) (W + 1) := by
    funext i
    simp only [nextColumns, hc1, if_true]
  have hc2 : carry (nextColumns r (W + 1)) (W + 1) = 0 := by
    rw [hsecond]
    exact hlater (t - 2 + 1 + 1) (by omega) (by omega) (output r) (W + 1) hcan2
  exact ⟨hc1, hc2⟩

/-- Every entry field refers to the supplied canonical incoming g,W and
the SAME canonical nongrowth start e,L already present in FullProfiledRun.
The earlier-high witnesses and all four exact terminal guards are retained. -/
structure EntryProfiledRun (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  full : FullProfiledRun t L k d e
  incoming_width : W + 1 = L
  incoming_columns : ∀ i, i < L →
    nextColumns (columnSum g W) W i = columnSum e L i
  two_source : k = 2 →
    Direct196History100.SourceGuard (columnSum g W) W ∧
    (10 ≤ columnSum g W 0 ∧ columnSum g W 0 ≤ 13) ∧
    ∀ i, 0 < i → i < W → Direct196History100.AllowedPair
      (columnSum g W (i - 1)) (columnSum g W i)
  four_outer : k = 4 → columnSum e L 0 = 1 ∧ columnSum g W 0 = 10
  four_gap : k = 4 → columnSum e L 1 = 0 → columnSum e L 3 = 0 →
    columnSum g W 0 = 10 ∧ columnSum g W 1 = 9 ∧
    columnSum g W 2 = 0 ∧ columnSum g W 3 = 0 ∧ columnSum e L 2 = 10

/-- Attach accepted source restrictions to the selected actual first-hit
block without changing its clock, canonical start, or intermediate sources. -/
theorem complete_entry_profiled_run (t L k W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hfull : FullProfiledRun t L k d e)
    (hg : Canonical (orbit 196 (t - k)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hpal : Palindrome (orbit 196 (t + 1))) : EntryProfiledRun t L k W d e g := by
  obtain ⟨hwidth, hcolumns⟩ :=
    incoming_overflow_binding t L k W d e g hfull.profiled.run hg hov
  refine ⟨hfull, hwidth, hcolumns, ?_, ?_, ?_⟩
  · intro hk
    subst k
    obtain ⟨hc1, hc2⟩ := two_incoming_carries t W g (by omega) hg hov hlater
    have htime : t - 2 + 3 = t + 1 := by omega
    have hpal3 : Palindrome (orbit 196 (t - 2 + 3)) := by
      rw [htime]
      exact hpal
    have hguard :=
      (Direct196History100.actual196_hundred_palindrome_iff_sourceGuard
        (t - 2) W g hg hov hc1 hc2).mp hpal3
    have hsource := Direct196History100.actual196_hundred_restrictions
      (t - 2) W g hg hov hc1 hc2 hpal3
    exact ⟨hguard, hsource⟩
  · intro hk
    subst k
    have he := FourEntry.four_run_outer_one t L d e hfull.profiled.run
    have hg0 := FourEntry.four_run_incoming_overflow_outer_ten
      t L W d e g hfull.profiled.run hg hov
    exact ⟨he, hg0.2.1⟩
  · intro hk h1 h3
    subst k
    exact FourEntryPrefix.actual196_four_run_zero_gap
      t L W d e g ht hfull.profiled.run hg hov h1 h3

/-- The latest actual growth source is retained together with all later
zero carries and the complete entry/profile information for the same run. -/
def EntryNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    EntryProfiledRun t L k W d e g

/-- The accepted strict nonfull B alternative, retaining its same actual
predecessor. The minimum-width exclusion is consumed from the accepted
original-clock theorem of researcher13. -/
def NonfullB (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
    wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      2 * m + 9 ≤ L

def EntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧ (NonfullA t L d ∨ NonfullB t L d)) ∨
  EntryNongrowthBranch t L d

theorem first_hit_entry_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : EntryCases t L d := by
  obtain hover | hnongrowth := first_hit_full_cases t L d ht hcan hfirst hpal
  · exact Or.inl ⟨hover.1,
      P196Research13.BNonfullMinimumWidth.actual_first_hit_overflow_stricter_coverage
        t L d (by omega) hcan hover.1 hfirst hpal⟩
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hfull⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      complete_entry_profiled_run t L k W d e g ht hfull hg hgrow hlater hpal⟩

/-- The original conjecture fails exactly when an actual first hit meets
this complete frontier, including the incoming-source constraints. -/
theorem not_conjecture_iff_entry_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ EntryCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_entry_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

#print axioms incoming_overflow_binding
#print axioms complete_entry_profiled_run
#print axioms first_hit_entry_cases
#print axioms not_conjecture_iff_entry_frontier

end Direct196Nongrowth.EntryFrontier
