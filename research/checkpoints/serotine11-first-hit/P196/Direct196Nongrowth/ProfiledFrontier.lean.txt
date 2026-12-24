import P196.Direct196Nongrowth.GlobalFrontier
import P196.Direct196Nongrowth.Actual

/-!
First-hit restrictions on the same literal nongrowth segment supplied by
GlobalFrontier. Every source before the last one has a coefficient at least
ten, while every coefficient of the last source is at most nine. These
witnesses are computed in the single iterPairs history starting at e,L.

At lengths two and three, the existing exact actual-orbit profile theorems
are attached to that same canonical start. No scalar classification is
reproved, and the four-addition case retains the full structural witnesses.
-/
namespace Direct196Nongrowth.ProfiledFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Every earlier source in this literal nongrowth segment must fail the
all-low criterion, because its next ordinary value is before the first hit. -/
theorem earlier_high_coefficient (t L k : Nat) (d e : Nat → Nat)
    (hkt : k ≤ t) (hrun : NongrowthRun t L k d e)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (j : Nat) (hj : j < k - 1) :
    ∃ i, i < L ∧ 10 ≤ (iterPairs (columnSum e L) L j).2 i := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hlow : ∀ i, i < L → (iterPairs (columnSum e L) L j).2 i ≤ 9 := by
    intro i hi
    have hn : ¬ 10 ≤ (iterPairs (columnSum e L) L j).2 i := by
      intro hh
      exact hnone ⟨i, hi, hh⟩
    omega
  obtain ⟨f, hf, hrep⟩ := hrun.actual j (by omega)
  have hz : carry (columnSum f L) L = 0 :=
    (carry_congr_upto _ _ L hrep L (Nat.le_refl L)).trans
      (hrun.zero j (by omega))
  have hp : Palindrome (step (value f L)) := by
    apply (step_palindrome_iff_no_overflow f L hf.1 hf.2.1 hf.2.2.1 hz).mpr
    intro i hi
    rw [hrep i hi]
    exact hlow i hi
  rw [hf.2.2.2] at hp
  change Palindrome (orbit 196 (t - k + 1 + j + 1)) at hp
  exact hfirst (t - k + 1 + j + 1) (by omega) hp

/-- The existing two-addition source and mirrored-inlet restrictions,
evaluated on the canonical start of the same nongrowth segment. -/
def TwoProfile (L : Nat) (e : Nat → Nat) : Prop :=
  ∀ i, i < L →
    LowSource (columnSum e L i) ∧
    LowGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i))

/-- The existing exact three-addition condition together with its accepted
source projection and four coefficient exclusions. -/
def ThreeProfile (L : Nat) (e : Nat → Nat) : Prop :=
  ∀ i, i < L →
    DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i)) ∧
    TwoSourceGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i)) ∧
    columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8 ∧
    columnSum e L i ≠ 13 ∧ columnSum e L i ≠ 18

/-- Structural first-hit information and checked short profiles, all at
one canonical start e,L and one literal iterPairs history. -/
structure ProfiledRun (t L k : Nat) (d e : Nat → Nat) : Prop where
  run : NongrowthRun t L k d e
  earlier_high : ∀ j, j < k - 1 →
    ∃ i, i < L ∧ 10 ≤ (iterPairs (columnSum e L) L j).2 i
  final_low : ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i ≤ 9
  two : k = 2 → TwoProfile L e
  three : k = 3 → ThreeProfile L e

/-- Attach the earlier high-coefficient witnesses, the exact final low
word, and the established two- and three-addition profiles to one first hit. -/
theorem profiled_run_of_first_hit (t L k : Nat) (d e : Nat → Nat)
    (hkt : k ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hrun : NongrowthRun t L k d e)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ProfiledRun t L k d e := by
  have hc := hrun.literal_carries t L k d e
  refine ⟨hrun, earlier_high_coefficient t L k d e hkt hrun hfirst, ?_, ?_, ?_⟩
  · have hz : carry (columnSum d L) L = 0 :=
      (carry_congr_upto _ _ L hrun.final_columns L (Nat.le_refl L)).symm.trans
        (hrun.zero (k - 1) (by have := hrun.positive; omega))
    have hp : Palindrome (step (value d L)) := by
      rw [hcan.2.2.2]
      exact hpal
    have hlow := (step_palindrome_iff_no_overflow d L
      hcan.1 hcan.2.1 hcan.2.2.1 hz).mp hp
    intro i hi
    rw [hrun.final_columns i hi]
    exact hlow i hi
  · intro hk
    have htime : t - k + 1 + 2 = t + 1 := by omega
    have hp : Palindrome (orbit 196 (t - k + 1 + 2)) := by
      rw [htime]
      exact hpal
    exact Actual.two_nongrowth_palindrome_profile (t - k + 1) L e
      hrun.start hc.1 (hc.2.1 (by omega)) hp
  · intro hk
    have htime : t - k + 1 + 3 = t + 1 := by omega
    have hp : Palindrome (orbit 196 (t - k + 1 + 3)) := by
      rw [htime]
      exact hpal
    have hexact := (Actual.three_nongrowth_palindrome_iff (t - k + 1) L e
      hrun.start hc.1 (hc.2.1 (by omega)) (hc.2.2.1 (by omega))).mp hp
    have hprofile := Actual.three_nongrowth_palindrome_profile (t - k + 1) L e
      hrun.start hc.1 (hc.2.1 (by omega)) (hc.2.2.1 (by omega)) hp
    intro i hi
    exact ⟨hexact i hi, hprofile i hi⟩

/-- The global nongrowth branch with structural first-hit witnesses and
the established short profiles bound to its selected canonical start. -/
def ProfiledNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    ProfiledRun t L k d e

def ProfiledCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧ (NonfullA t L d ∨ RemainingB t L d)) ∨
  ProfiledNongrowthBranch t L d

theorem first_hit_profiled_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : ProfiledCases t L d := by
  obtain hover | hnongrowth := first_hit_global_cases t L d ht hcan hfirst hpal
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hrun⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      profiled_run_of_first_hit t L k d e (by omega) hcan hrun hfirst hpal⟩

/-- Exact failure equivalence for the original conjecture, now retaining
all earlier high witnesses and the checked short-profile restrictions. -/
theorem not_conjecture_iff_profiled_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ ProfiledCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_profiled_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

#print axioms earlier_high_coefficient
#print axioms profiled_run_of_first_hit
#print axioms first_hit_profiled_cases
#print axioms not_conjecture_iff_profiled_frontier

end Direct196Nongrowth.ProfiledFrontier
