import P196.Direct196Nongrowth.K3NotNineHighSecondExclusion

/-! SOURCE_ONLY_UNCOMPILED. Complete eleven-premise literal type audit.
The final21-case predicate is expanded here; no native audit has run. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineHighSecondExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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
    ¬ (columnSum g W 0 = 11 ∧ 11 ≤ columnSum g W 1) ∧
    (((columnSum g W 0) = 10 ∧ (columnSum e L 0) = 1 ∧
    (((columnSum d L 0) = 4 ∧
      (((columnSum g W 1) = 0 ∧ (columnSum e L 1) = 1) ∨ (((columnSum g W 1) = 1 ∨ (columnSum g W 1) = 10) ∧ (columnSum e L 1) = 2) ∨
        ((columnSum g W 1) = 9 ∧ ((columnSum e L 1) = 0 ∨ (columnSum e L 1) = 1)))) ∨
     ((columnSum d L 0) = 5 ∧
      ((((columnSum g W 1) = 3 ∨ (columnSum g W 1) = 12) ∧ (columnSum e L 1) = 4) ∨
       (((columnSum g W 1) = 4 ∨ (columnSum g W 1) = 13) ∧ (columnSum e L 1) = 5) ∨
       (((columnSum g W 1) = 5 ∨ (columnSum g W 1) = 14) ∧ (columnSum e L 1) = 6) ∨
       (((columnSum g W 1) = 6 ∨ (columnSum g W 1) = 15) ∧ (columnSum e L 1) = 7))) ∨
     ((columnSum g W 1) = 18 ∧ (columnSum e L 1) = 10 ∧ (columnSum d L 0) = 6))) ∨
  ((columnSum g W 0) = 11 ∧ (columnSum e L 0) = 2 ∧
    (((columnSum d L 0) = 8 ∧
      (((columnSum g W 1) = 0 ∧ (columnSum e L 1) = 2) ∨ ((columnSum g W 1) = 9 ∧ ((columnSum e L 1) = 1 ∨ (columnSum e L 1) = 2)))) ∨
     ((columnSum d L 0) = 9 ∧
      (((columnSum g W 1) = 2 ∧ (columnSum e L 1) = 4) ∨
       ((columnSum g W 1) = 3 ∧ (columnSum e L 1) = 5) ∨
       ((columnSum g W 1) = 4 ∧ (columnSum e L 1) = 6) ∨
       ((columnSum g W 1) = 5 ∧ (columnSum e L 1) = 7)))))) :=
  full_leaf_twenty_one_head_cases t L W d e g
    ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNineHighSecondExclusion.full_leaf_twenty_one_head_cases

