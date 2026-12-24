import P196.Direct196Nongrowth.StrongEntryFrontier
import P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth

/-!
Attach the original 001000 one-nine exclusion to the SAME selected k,g,W,e
in the complete actual first-hit frontier. When k=3 and the first interior
postgrowth coefficient is9, at least one of the two preceding actual
transitions grows. All original overflow alternatives and k=1..4 records
are retained. This does not exclude the remaining first-hit frontier.

Source-only continuation. The imported OneNineTwoNongrowth packet and this
module require actual strict compilation, same-object replay, and audits.
-/
namespace Direct196Nongrowth.OneNineEntryFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.StrongEntryFrontier
open P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The two actual sources immediately before the selected k=3 incoming
growth cannot both have zero final carry. Their widths are independent. -/
def PrecedingGrowth (t : Nat) : Prop :=
  ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 (t-5)) f K →
    ∀ (r : Nat → Nat) (R : Nat), Canonical (orbit 196 (t-4)) r R →
      carry (columnSum f K) K = 1 ∨ carry (columnSum r R) R = 1

/-- The six transitions are the original actual001000 window, not an
independently chosen prefix path. Only canonical uniqueness identifies
widths, and only physical-column agreement transports the carries. -/
theorem three_one_nine_preceding_growth
    (t L W : Nat) (e g : Nat → Nat) (ht : 5 ≤ t)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he : Canonical (orbit 196 (t-3+1)) e L)
    (hlater : ∀ s, t-3 < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0)
    (hpal : Palindrome (orbit 196 (t+1)))
    (he9 : columnSum e L 1 = 9) : PrecedingGrowth t := by
  intro f K hf r R hr
  rcases actual_overflow_cases f K hf.2.1 with hz0 | hf1
  · rcases actual_overflow_cases r R hr.2.1 with hr0 | hr1
    · exfalso
      obtain ⟨a, A, ha, hlo, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-5)
      have hwA : K = A :=
        (DecimalPrefixObstruction.canonical_columns_agree
          (orbit 196 (t-5)) f a K A hf ha).1
      have hK : 3 ≤ K := by omega
      let q0 := columnSum f K
      let q1 := nextColumns q0 K
      let q2 := twoColumns q0 K
      let q3 := nextColumns q2 K
      let q4 := nextColumns q3 (K+1)
      let q5 := nextColumns q4 (K+1)
      have hw0 : nextWidth q0 K = K := by simp only [nextWidth, q0, hz0, if_true]
      obtain ⟨d1, hd1, hrep1⟩ := representation_next
        (orbit 196 (t-5)) f q0 K hf (fun _ _ => rfl)
      rw [hw0] at hd1 hrep1
      change Canonical (orbit 196 (t-5+1)) d1 K at hd1
      rw [show t-5+1 = t-4 by omega] at hd1
      obtain ⟨hwR, hcols1⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t-4)) d1 r K R hd1 hr
      subst R
      have hq1r : ∀ i, i < K → q1 i = columnSum r K i := by
        intro i hi
        exact (hrep1 i hi).symm.trans (hcols1 i hi)
      have hz1 : carry q1 K = 0 :=
        (carry_congr_upto q1 (columnSum r K) K hq1r K (Nat.le_refl K)).trans hr0
      have hw1 : nextWidth q1 K = K := by simp only [nextWidth, hz1, if_true]
      obtain ⟨d2, hd2, hrep2⟩ := representation_next
        (orbit 196 (t-4)) d1 q1 K hd1 hrep1
      rw [hw1] at hd2 hrep2
      change Canonical (orbit 196 (t-4+1)) d2 K at hd2
      rw [show t-4+1 = t-3 by omega] at hd2
      obtain ⟨hwW, hcols2⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t-3)) d2 g K W hd2 hg
      subst W
      have hq2g : ∀ i, i < K → q2 i = columnSum g K i := by
        intro i hi
        exact (hrep2 i hi).symm.trans (hcols2 i hi)
      have hg2 : carry q2 K = 1 :=
        (carry_congr_upto q2 (columnSum g K) K hq2g K (Nat.le_refl K)).trans hov
      have hw2 : nextWidth q2 K = K+1 := by
        simp only [nextWidth, hg2, Nat.one_ne_zero, if_false]
      obtain ⟨d3, hd3, hrep3⟩ := representation_next
        (orbit 196 (t-3)) d2 q2 K hd2 hrep2
      rw [hw2] at hd3 hrep3
      change Canonical (orbit 196 (t-3+1)) d3 (K+1) at hd3
      obtain ⟨_, hcols3⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 (t-3+1)) d3 e (K+1) L hd3 he
      have h9 : q3 1 = 9 :=
        (hrep3 1 (by omega)).symm.trans ((hcols3 1 (by omega)).trans he9)
      have hd3zero := hlater (t-3+1) (by omega) (by omega) d3 (K+1) hd3
      have hz3 : carry q3 (K+1) = 0 :=
        (carry_congr_upto (columnSum d3 (K+1)) q3 (K+1)
          hrep3 (K+1) (Nat.le_refl _)).symm.trans hd3zero
      have hw3 : nextWidth q3 (K+1) = K+1 := by
        simp only [nextWidth, hz3, if_true]
      obtain ⟨d4, hd4, hrep4⟩ := representation_next
        (orbit 196 (t-3+1)) d3 q3 (K+1) hd3 hrep3
      rw [hw3] at hd4 hrep4
      change Canonical (orbit 196 (t-3+1+1)) d4 (K+1) at hd4
      have hd4zero := hlater (t-3+1+1) (by omega) (by omega) d4 (K+1) hd4
      have hz4 : carry q4 (K+1) = 0 :=
        (carry_congr_upto (columnSum d4 (K+1)) q4 (K+1)
          hrep4 (K+1) (Nat.le_refl _)).symm.trans hd4zero
      have hw4 : nextWidth q4 (K+1) = K+1 := by
        simp only [nextWidth, hz4, if_true]
      obtain ⟨d5, hd5, hrep5⟩ := representation_next
        (orbit 196 (t-3+1+1)) d4 q4 (K+1) hd4 hrep4
      rw [hw4] at hd5 hrep5
      change Canonical (orbit 196 (t-3+1+1+1)) d5 (K+1) at hd5
      have hd5zero := hlater (t-3+1+1+1) (by omega) (by omega) d5 (K+1) hd5
      have hz5 : carry q5 (K+1) = 0 :=
        (carry_congr_upto (columnSum d5 (K+1)) q5 (K+1)
          hrep5 (K+1) (Nat.le_refl _)).symm.trans hd5zero
      have hexclude := actual196_001000_one_nine_excludes_palindrome
        (t-5) f K hf hK hz0 hz1 hg2 hz3 hz4 hz5 h9
      apply hexclude
      simpa only [show t-5+6 = t+1 by omega] using hpal
    · exact Or.inr hr1
  · exact Or.inl hf1

/-- Preserve every original strengthened entry field, adding a restriction
only to the original k=3 row when its first interior coefficient is9. -/
structure OneNineEntryProfiledRun
    (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  original : StrongEntryProfiledRun t L k W d e g
  three : k = 3 → columnSum e L 1 = 9 → PrecedingGrowth t

theorem complete_one_nine_entry_profiled_run
    (t L k W : Nat) (d e g : Nat → Nat) (ht : 5 ≤ t)
    (hold : StrongEntryProfiledRun t L k W d e g)
    (hg : Canonical (orbit 196 (t-k)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t-k < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0)
    (hpal : Palindrome (orbit 196 (t+1))) :
    OneNineEntryProfiledRun t L k W d e g := by
  refine ⟨hold, ?_⟩
  intro hk he9
  subst k
  exact three_one_nine_preceding_growth t L W e g ht hg hov
    hold.entry.full.profiled.run.start hlater hpal he9

/-- Keep the identical selected tuple and every original condition. -/
def OneNineEntryNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t-k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t-k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    OneNineEntryProfiledRun t L k W d e g

def OneNineEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  OneNineEntryNongrowthBranch t L d

/-- Refine the accepted global classification directly. No alternative or
supplied actual orbit row is removed without its proved restriction. -/
theorem first_hit_one_nine_entry_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) : OneNineEntryCases t L d := by
  obtain hover | hnongrowth := first_hit_strong_entry_cases t L d ht hcan hfirst hpal
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hov, hlater, hold⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hov, hlater,
      complete_one_nine_entry_profiled_run t L k W d e g (by omega)
        hold hg hov hlater hpal⟩

/-- The complete refined frontier remains equivalent to failure of the
original conjecture; the new restriction does not itself settle it. -/
theorem not_conjecture_iff_one_nine_entry_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t+1)) ∧ OneNineEntryCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_one_nine_entry_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t+1) hpal

#print axioms three_one_nine_preceding_growth
#print axioms complete_one_nine_entry_profiled_run
#print axioms first_hit_one_nine_entry_cases
#print axioms not_conjecture_iff_one_nine_entry_frontier

end Direct196Nongrowth.OneNineEntryFrontier
