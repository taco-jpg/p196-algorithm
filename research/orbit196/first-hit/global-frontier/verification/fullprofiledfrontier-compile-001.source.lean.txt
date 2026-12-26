import P196.Direct196Nongrowth.ProfiledFrontier
import P196.Direct196Nongrowth.ActualTwo
import P196.Direct196Nongrowth.ActualFour

/-!
Exact terminal guards for all four possible lengths of the last actual
nongrowth block. The earlier-high witnesses and canonical literal history
from ProfiledFrontier are retained without alteration.

The guard for length four is the calculated TripleLowGuard at the same
canonical start e,L. The length-two converse is supplied by ActualTwo.
Every branch is a necessary condition for the same actual first hit; no
existence or exclusion of one of the remaining branches is asserted.
-/
namespace Direct196Nongrowth.FullProfiledFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The exact source guard for the selected last-block length. Every carry
is calculated from e or its literal successors at the same physical width. -/
def TerminalGuard (k L : Nat) (e : Nat → Nat) : Prop :=
  match k with
  | 1 => ∀ i, i < L → columnSum e L i ≤ 9
  | 2 => ∀ i, i < L → LowGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i))
  | 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
  | 4 => ∀ i, i < L → TripleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
      (carry (nextColumns (nextColumns (columnSum e L) L) L) i +
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L - 1 - i))
  | _ => False

/-- A single exact ordinary-orbit criterion for the final value of the
selected one-through-four-addition nongrowth block to be a palindrome. -/
theorem nongrowth_palindrome_iff_terminal_guard (t L k : Nat) (d e : Nat → Nat)
    (hkt : k ≤ t) (hk4 : k ≤ 4) (hrun : NongrowthRun t L k d e) :
    Palindrome (orbit 196 (t + 1)) ↔ TerminalGuard k L e := by
  have hc := hrun.literal_carries t L k d e
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    have := hrun.positive
    omega
  rcases hk with rfl | rfl | rfl | rfl
  · have htime : t - 1 + 1 = t := by omega
    have hcan := hrun.start
    rw [htime] at hcan
    have hiff := step_palindrome_iff_no_overflow e L
      hcan.1 hcan.2.1 hcan.2.2.1 hc.1
    rw [hcan.2.2.2] at hiff
    exact hiff
  · have htime : t - 2 + 1 + 2 = t + 1 := by omega
    have hiff := ActualTwo.two_nongrowth_palindrome_iff (t - 2 + 1) L e
      hrun.start hc.1 (hc.2.1 (by decide))
    rw [htime] at hiff
    exact hiff
  · have htime : t - 3 + 1 + 3 = t + 1 := by omega
    have hiff := Actual.three_nongrowth_palindrome_iff (t - 3 + 1) L e
      hrun.start hc.1 (hc.2.1 (by decide)) (hc.2.2.1 (by decide))
    rw [htime] at hiff
    exact hiff
  · have htime : t - 4 + 1 + 4 = t + 1 := by omega
    have hiff := ActualFour.four_nongrowth_palindrome_iff (t - 4 + 1) L e
      hrun.start hc.1 (hc.2.1 (by decide)) (hc.2.2.1 (by decide))
      (hc.2.2.2 (by decide))
    rw [htime] at hiff
    exact hiff

/-- The already checked first-hit structure together with the exact
terminal guard for its actual last-block length. -/
structure FullProfiledRun (t L k : Nat) (d e : Nat → Nat) : Prop where
  profiled : ProfiledRun t L k d e
  terminal_guard : TerminalGuard k L e

theorem complete_profiled_run (t L k : Nat) (d e : Nat → Nat)
    (hkt : k ≤ t) (hk4 : k ≤ 4) (hprofiled : ProfiledRun t L k d e)
    (hpal : Palindrome (orbit 196 (t + 1))) : FullProfiledRun t L k d e :=
  ⟨hprofiled, (nongrowth_palindrome_iff_terminal_guard t L k d e
    hkt hk4 hprofiled.run).mp hpal⟩

/-- The actual latest-growth source and all later zero carries are
retained beside the fully profiled literal nongrowth segment. -/
def FullNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    FullProfiledRun t L k d e

def FullCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧ (NonfullA t L d ∨ RemainingB t L d)) ∨
  FullNongrowthBranch t L d

theorem first_hit_full_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : FullCases t L d := by
  obtain hover | hnongrowth := first_hit_profiled_cases t L d ht hcan hfirst hpal
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hprofiled⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      complete_profiled_run t L k d e (by omega) hk4 hprofiled hpal⟩

/-- Original-conjecture failure is equivalent to an actual first hit
meeting the accepted overflow alternatives or one fully profiled last block. -/
theorem not_conjecture_iff_full_profiled_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧ FullCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_full_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t + 1) hpal

#print axioms nongrowth_palindrome_iff_terminal_guard
#print axioms complete_profiled_run
#print axioms first_hit_full_cases
#print axioms not_conjecture_iff_full_profiled_frontier

end Direct196Nongrowth.FullProfiledFrontier
