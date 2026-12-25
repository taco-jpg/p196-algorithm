import P196.Direct196Nongrowth.K3NotNinePredecessorRefinement

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNinePredecessorRefinement
set_option autoImplicit false
set_option Elab.async false

example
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
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t - 4)) r R ∧ 2 ≤ R ∧
      PredecessorCases (columnSum r R) R g W ∧
      ((columnSum g W 0 = 11 ∨ 10 ≤ columnSum g W 1) →
        carry (columnSum r R) R = 0) :=
  full_leaf_predecessor_refinement
    t L W d e g ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNinePredecessorRefinement.full_leaf_predecessor_refinement
