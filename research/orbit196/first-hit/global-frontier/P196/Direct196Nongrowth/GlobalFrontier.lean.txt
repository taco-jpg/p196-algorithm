import P196.Direct196Nongrowth.FirstHitReduction
import P196.Direct196Nongrowth.LastGrowthWindow

/-!
The original decimal196 statement reduced to one exhaustive first-hit
frontier. A final overflow retains the accepted reduced A/B alternatives.
A final nongrowth carries an actual latest growth at distance one through
four, followed by one literal fixed-width orbit segment.

The fixed-width source is canonical for ordinary time t-k+1 and has exactly
the final source width L. Its k successive additions have actual zero final
carries, its penultimate pair word is the supplied actual source at time t,
and its last state is the ordinary value at t+1. No branch is excluded here.
-/
namespace Direct196Nongrowth.GlobalFrontier

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization CarryHistory
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.LastGrowthWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A literal k-addition nongrowth segment on the original ordinary orbit.
The canonical start and every iterated pair word have the final width L. -/
structure NongrowthRun (t L k : Nat) (d e : Nat → Nat) : Prop where
  positive : 1 ≤ k
  start : Canonical (orbit 196 (t - k + 1)) e L
  width : ∀ j, j ≤ k → (iterPairs (columnSum e L) L j).1 = L
  actual : ∀ j, j ≤ k → ∃ f,
    Canonical (orbit 196 (t - k + 1 + j)) f L ∧
    ∀ i, i < L → columnSum f L i = (iterPairs (columnSum e L) L j).2 i
  zero : ∀ j, j < k → carry (iterPairs (columnSum e L) L j).2 L = 0
  final_columns : ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i = columnSum d L i

/-- Bind the actual zero-carry interval to canonical digits at its start.
The width equality follows from the accepted width update and canonical
uniqueness; no growth-frequency or predecessor theorem is reproved. -/
theorem nongrowth_run_of_actual_interval (t L k : Nat) (d : Nat → Nat)
    (hk : 1 ≤ k) (hkt : k ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hlater : ∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (W : Nat),
      Canonical (orbit 196 s) f W → carry (columnSum f W) W = 0) :
    ∃ e, NongrowthRun t L k d e := by
  obtain ⟨e, W, he, _, _⟩ := numeric196_width_bounds (t - k + 1)
  have hactual : ∀ j, ∃ f,
      Canonical (orbit 196 (t - k + 1 + j)) f
        (iterPairs (columnSum e W) W j).1 ∧
      ∀ i, i < (iterPairs (columnSum e W) W j).1 →
        columnSum f (iterPairs (columnSum e W) W j).1 i =
          (iterPairs (columnSum e W) W j).2 i := by
    intro j
    obtain ⟨f, hf, hrep⟩ := iterPairs_representation
      (orbit 196 (t - k + 1)) e (columnSum e W) W j he (fun _ _ => rfl)
    rw [← LychrelCertificates.orbit_add] at hf
    exact ⟨f, hf, hrep⟩
  have hz : ∀ j, j < k →
      carry (iterPairs (columnSum e W) W j).2
        (iterPairs (columnSum e W) W j).1 = 0 := by
    intro j hj
    obtain ⟨f, hf, hrep⟩ := hactual j
    have hfzero := hlater (t - k + 1 + j) (by omega) (by omega)
      f (iterPairs (columnSum e W) W j).1 hf
    exact (carry_congr_upto _ _ _ hrep _ (Nat.le_refl _)).symm.trans hfzero
  have ha := NormalizationBridge.canonical_admissible _ _ _ he
  have hw : ∀ j, j ≤ k → (iterPairs (columnSum e W) W j).1 = W := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hzero := hz j (by omega)
      change nextWidth (iterPairs (columnSum e W) W j).2
        (iterPairs (columnSum e W) W j).1 = W
      rw [PaperLowCenters.width_add_carry _ _
        (iterPairs_admissible _ _ _ ha), hzero, Nat.add_zero, hprev]
  obtain ⟨f, hf, hrep⟩ := hactual (k - 1)
  have htime : t - k + 1 + (k - 1) = t := by omega
  rw [htime, hw (k - 1) (by omega)] at hf
  rw [hw (k - 1) (by omega)] at hrep
  obtain ⟨hWL, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hf hcan
  subst W
  refine ⟨e, hk, he, hw, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, ha, hr⟩ := hactual j
    rw [hw j hj] at ha hr
    exact ⟨a, ha, hr⟩
  · intro j hj
    have h := hz j hj
    rw [hw j (by omega)] at h
    exact h
  · intro i hi
    rw [← hrep i hi]
    simp only [columnSum, reflected]
    rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]

/-- The exact literal carries required by the one-, two-, three-, and
four-addition nongrowth criteria. Every expression starts at the same e,L. -/
theorem NongrowthRun.literal_carries (t L k : Nat) (d e : Nat → Nat)
    (h : NongrowthRun t L k d e) :
    carry (columnSum e L) L = 0 ∧
    (2 ≤ k → carry (nextColumns (columnSum e L) L) L = 0) ∧
    (3 ≤ k → carry (nextColumns (nextColumns (columnSum e L) L) L) L = 0) ∧
    (4 ≤ k → carry
      (nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L) L = 0) := by
  have h0 : carry (columnSum e L) L = 0 := h.zero 0 (by have := h.positive; omega)
  have h1 : 2 ≤ k → carry (nextColumns (columnSum e L) L) L = 0 := by
    intro hk
    exact h.zero 1 (by omega)
  have h2 : 3 ≤ k →
      carry (nextColumns (nextColumns (columnSum e L) L) L) L = 0 := by
    intro hk
    simpa only [iterPairs, nextWidth, h0, if_true] using h.zero 2 (by omega)
  refine ⟨h0, h1, h2, ?_⟩
  intro hk
  simpa only [iterPairs, nextWidth, h0, h1 (by omega), if_true] using h.zero 3 (by omega)

/-- The final-nongrowth branch, retaining the actual last growth and every
subsequent actual carry, together with a literal fixed-width source. -/
def NongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    NongrowthRun t L k d e

/-- The two exhaustive final-step alternatives. The nongrowth alternative
includes the bounded latest-growth clock; all states are ordinary196 states. -/
def GlobalCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧ (NonfullA t L d ∨ RemainingB t L d)) ∨
  NongrowthBranch t L d

theorem first_hit_global_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : GlobalCases t L d := by
  obtain hzero | hover := first_hit_final_cases t L d ht hcan hfirst hpal
  · obtain ⟨hz, hlow⟩ := hzero
    obtain ⟨k, hk, hk4, ⟨g, W, hg, hgrow⟩, hlater⟩ :=
      actual196_last_growth t L d (by omega) hcan hz
    obtain ⟨e, hrun⟩ := nongrowth_run_of_actual_interval t L k d hk
      (by omega) hcan hlater
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hrun⟩
  · exact Or.inl hover

/-- An exact exhaustive frontier for failure of the original conjecture.
The final palindrome and the full no-earlier-hit condition remain explicit. -/
theorem not_conjecture_iff_global_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ GlobalCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_global_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

/-- Proving the original all-time assertion requires excluding every record
of this actual global frontier. This interface supplies no such exclusion. -/
theorem conjecture_iff_excluded_global_frontier :
    Decimal196Conjecture ↔
      ∀ (t L : Nat) (d : Nat → Nat),
        110 ≤ t → Canonical (orbit 196 t) d L →
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) →
        Palindrome (orbit 196 (t + 1)) → GlobalCases t L d → False := by
  classical
  constructor
  · intro h t L d ht hcan hfirst hpal hcases
    exact h (t + 1) hpal
  · intro hexclude
    apply Classical.byContradiction
    intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ :=
      not_conjecture_iff_global_frontier.mp hnot
    exact hexclude t L d ht hcan hfirst hpal hcases

#print axioms nongrowth_run_of_actual_interval
#print axioms NongrowthRun.literal_carries
#print axioms first_hit_global_cases
#print axioms not_conjecture_iff_global_frontier
#print axioms conjecture_iff_excluded_global_frontier

end Direct196Nongrowth.GlobalFrontier
