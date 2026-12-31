import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Overflow.BThreeFourTenSaturated

/-!
Source-only refinement of the accepted global first-hit frontier.
The SAME k=2 incoming row retains its complete SourceGuard and adjacency
restrictions. Accepted actual-orbit prefix theorems remove three selected
prefix alternatives. No theorem excludes the entire k=2 branch.
-/
namespace Direct196Nongrowth.TwoEntryActualPrefixResidual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- The exact k=2 source restrictions and the added actual-prefix exclusions.
The carries inside SourceGuard are calculated from the SAME whole word.
The original nongrowth start e,L is retained alongside incoming g,W. -/
def TwoSourceResidual (L W : Nat) (e g : Nat → Nat) : Prop :=
  4 ≤ W ∧
  Direct196History100.SourceGuard (columnSum g W) W ∧
  (10 ≤ columnSum g W 0 ∧ columnSum g W 0 ≤ 13) ∧
  (∀ i, 0 < i → i < W →
    Direct196History100.AllowedPair
      (columnSum g W (i - 1)) (columnSum g W i)) ∧
  (∀ v, v < 2 →
    wordPrefix (columnSum g W) 3 ≠ [12,18,v]) ∧
  wordPrefix (columnSum g W) 3 ≠ [12,10,18] ∧
  wordPrefix (columnSum e L) 3 ≠ [3,4,10]

/-- Only the already accepted canonical width bound is consumed here. -/
private theorem incoming_room (t W : Nat) (g : Nat → Nat)
    (ht : 110 ≤ t) (hg : Canonical (orbit 196 (t - 2)) g W) :
    4 ≤ W := by
  obtain ⟨a, V, ha, hbound, _upper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 2)
  have hW := (SevenColumnKernel.PalindromeBridge.canonical_unique hg ha).1
  rw [← hW] at hbound
  omega

/-- Preserve the whole supplied parent record, including its original
first-hit history. No new incoming row, clock, carry, or occurrence is chosen. -/
theorem same_two_source_residual
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hentry : IncomingEntryProfiledRun t L 2 W d e g) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
      TwoSourceResidual L W e g := by
  have hroom := incoming_room t W g ht hg
  have hwidth := hentry.strong.entry.incoming_width
  have hsource := hentry.strong.entry.two_source rfl
  obtain ⟨hguard, hhead, hpairs⟩ := hsource
  have hterminal := hentry.strong.entry.full.terminal_guard
  change (∀ i, i < L →
    LowGuard (columnSum e L i) (carry (columnSum e L) i)
      (carry (columnSum e L) (L - 1 - i))) at hterminal
  refine ⟨hentry, hroom, hguard, hhead, hpairs, ?_, ?_, ?_⟩
  · intro v hv hprefix
    exact Direct196Overflow.BThreeFourTenSaturated.actual_twelve_eighteen_small_impossible
      (t - 2) W v g hv hg hprefix
  · intro hprefix
    have h2 : columnSum g W 2 = 18 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
    have h3 :=
      Direct196Overflow.BThreeFourTenSaturated.actual_twelve_ten_eighteen_fourth_eq_eighteen
        (t - 2) W g hg hprefix
    have hpair := hpairs 3 (by decide) (by omega)
    change Direct196History100.AllowedPair
      (columnSum g W 2) (columnSum g W 3) at hpair
    rw [h2, h3] at hpair
    exact (by decide : ¬ Direct196History100.AllowedPair 18 18) hpair
  · intro hprefix
    have hstart := hentry.strong.entry.full.profiled.run.start
    have h3 :=
      Direct196Overflow.BThreeFourTenSaturated.actual_three_four_ten_fourth_eq_eighteen
        (t - 2 + 1) L e hstart hprefix
    have hlow := hterminal 3 (by omega)
    rw [h3] at hlow
    rcases hlow with h | h
    · have hfalse := h.1
      omega
    · have hfalse := h.2
      change 16 + carry (columnSum e L) 3 +
        carry (columnSum e L) (L - 1 - 3) ≤ 9 at hfalse
      omega

/-- The complete accepted case split with a k=2-only strengthening.
Every old witness and every old field is retained in the same order. -/
def RefinedEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g))

/-- The exact original actual196 first-hit premises suffice. The whole
old result is returned first; the same selected witnesses receive the
new exclusions only when their original length is k=2. -/
theorem first_hit_two_source_residual
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ RefinedEntryCases t L d := by
  have hOld := first_hit_incoming_entry_cases t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry⟩ :=
      hnongrowth
    refine Or.inr
      ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry, ?_⟩
    intro hk2
    subst k
    exact (same_two_source_residual t L W d e g ht hg hentry).2

#print axioms TwoSourceResidual
#print axioms same_two_source_residual
#print axioms RefinedEntryCases
#print axioms first_hit_two_source_residual

end Direct196Nongrowth.TwoEntryActualPrefixResidual
