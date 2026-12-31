import P196.Direct196Nongrowth.TwoEntryActualPrefixResidual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual

set_option autoImplicit false
set_option Elab.async false

example (L W : Nat) (e g : Nat → Nat) :
    TwoSourceResidual L W e g ↔
      (4 ≤ W ∧
      Direct196History100.SourceGuard (columnSum g W) W ∧
      (10 ≤ columnSum g W 0 ∧ columnSum g W 0 ≤ 13) ∧
      (∀ i, 0 < i → i < W →
        Direct196History100.AllowedPair
          (columnSum g W (i - 1)) (columnSum g W i)) ∧
      (∀ v, v < 2 →
        wordPrefix (columnSum g W) 3 ≠ [12,18,v]) ∧
      wordPrefix (columnSum g W) 3 ≠ [12,10,18] ∧
      wordPrefix (columnSum e L) 3 ≠ [3,4,10]) := Iff.rfl

example
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hentry : IncomingEntryProfiledRun t L 2 W d e g) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
      TwoSourceResidual L W e g :=
  same_two_source_residual t L W d e g ht hg hentry

example (t L : Nat) (d : Nat → Nat) :
    RefinedEntryCases t L d ↔
      ((carry (columnSum d L) L = 1 ∧
        (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
      (carry (columnSum d L) L = 0 ∧
        (∀ i, i < L → columnSum d L i ≤ 9) ∧
        ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
          1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
          carry (columnSum g W) W = 1 ∧
          (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
            Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
          IncomingEntryProfiledRun t L k W d e g ∧
          (k = 2 → TwoSourceResidual L W e g))) := Iff.rfl

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ RefinedEntryCases t L d :=
  first_hit_two_source_residual t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryActualPrefixResidual.TwoSourceResidual
#print axioms Direct196Nongrowth.TwoEntryActualPrefixResidual.same_two_source_residual
#print axioms Direct196Nongrowth.TwoEntryActualPrefixResidual.RefinedEntryCases
#print axioms Direct196Nongrowth.TwoEntryActualPrefixResidual.first_hit_two_source_residual
