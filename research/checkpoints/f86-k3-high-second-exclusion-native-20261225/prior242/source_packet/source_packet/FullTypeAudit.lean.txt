import P196.Direct196Nongrowth.K3NotNineHighSecondAncestry

/-! SOURCE_ONLY_UNCOMPILED: explicit complete public type, no native audit yet. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineHighSecondAncestry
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
    ((columnSum g W 0 = 11 ∧ 11 ≤ columnSum g W 1) →
      ∃ (p : Nat → Nat) (P : Nat) (u : Nat → Nat),
        Canonical (orbit 196 (t - 7)) p P ∧
        carry (columnSum p P) P = 1 ∧ columnSum p P 0 = 10 ∧
        Canonical (orbit 196 (t - 6)) u W ∧ W = P + 1 ∧
        columnSum u W 0 = 1 ∧
        carry (columnSum u W) W = 0 ∧
        carry (nextColumns (columnSum u W) W) W = 0 ∧
        carry (nextColumns (nextColumns (columnSum u W) W) W) W = 0 ∧
        ∀ i, i < W →
          nextColumns (nextColumns (nextColumns (columnSum u W) W) W) W i =
            columnSum g W i) :=
  full_leaf_high_second_ancestry t L W d e g ht hcan hfirst hpal hfinal hlow
    hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNineHighSecondAncestry.full_leaf_high_second_ancestry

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
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 3 ∨ columnSum g W 1 = 4 ∨ columnSum g W 1 = 5)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧ W = K + 1 ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum v K) K = 1 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum u K 0 = 7 ∧ columnSum v K 0 = 14 ∧ columnSum r W 0 = 5 ∧
        (columnSum r W 1 = 11 ∨ columnSum r W 1 = 12) ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i)) :=
  full_leaf_middle_second_clock010 t L W d e g
    ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNineHighSecondAncestry.full_leaf_middle_second_clock010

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
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 3 ∨ columnSum g W 1 = 4 ∨ columnSum g W 1 = 5)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧ W = K + 1 ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum v K) K = 1 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum u K 0 = 7 ∧ columnSum v K 0 = 14 ∧ columnSum r W 0 = 5 ∧
        (columnSum r W 1 = 11 ∨ columnSum r W 1 = 12) ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i) ∧
        ((columnSum r W 1 = 11 ∧ columnSum g W 1 = 3 ∧
          carry (columnSum r W) (W - 2) = 1 ∧
          ((columnSum u K 1 = 3 ∧ columnSum v K 1 = 6 ∧ carry (columnSum u K) (K - 2) = 0) ∨
           (columnSum u K 1 = 7 ∧ columnSum v K 1 = 15 ∧ carry (columnSum u K) (K - 2) = 1))) ∨
         (columnSum r W 1 = 12 ∧
          ((columnSum g W 1 = 4 ∧ carry (columnSum r W) (W - 2) = 0) ∨
           (columnSum g W 1 = 5 ∧ carry (columnSum r W) (W - 2) = 1)) ∧
          ((columnSum u K 1 = 3 ∧ columnSum v K 1 = 7 ∧ carry (columnSum u K) (K - 2) = 1) ∨
           (columnSum u K 1 = 8 ∧ columnSum v K 1 = 16 ∧ carry (columnSum u K) (K - 2) = 0))))) :=
  full_leaf_middle_second_clock010_prefix_pairs t L W d e g
    ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNineHighSecondAncestry.full_leaf_middle_second_clock010_prefix_pairs

/-! SOURCE_ONLY_UNCOMPILED: literal fourth endpoint, with both new predicates expanded. -/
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
    ((columnSum g W 0 = 11 ∧
      (columnSum g W 1 = 0 ∨ columnSum g W 1 = 2)) →
      ∃ (u v r : Nat → Nat) (K : Nat),
        3 ≤ K ∧
        Canonical (orbit 196 (t - 6)) u K ∧
        Canonical (orbit 196 (t - 5)) v K ∧
        Canonical (orbit 196 (t - 4)) r W ∧
        carry (columnSum u K) K = 0 ∧
        carry (columnSum r W) W = 0 ∧
        columnSum r W 0 = 5 ∧ carry (columnSum r W) (W - 2) = 0 ∧
        (∀ i, i < K →
          nextColumns (columnSum u K) K i = columnSum v K i) ∧
        (∀ i, i < W →
          nextColumns (columnSum v K) K i = columnSum r W i) ∧
        (∀ i, i < W →
          nextColumns (columnSum r W) W i = columnSum g W i) ∧
        (  (carry (columnSum v K) K = 0 ∧ W = K ∧
    (columnSum u K) 0 = 1 ∧ (columnSum v K) 0 = 2 ∧ (columnSum u K) 1 = 7 ∧ (columnSum v K) 1 = 15 ∧
    carry (columnSum u K) (K - 2) = 1 ∧
    (((columnSum g W) 1 = 0 ∧ (columnSum r W) 1 = 10 ∧ carry (columnSum v K) (K - 2) = 0 ∧
      ((columnSum u K) 2 = 10 ∨ (columnSum u K) 2 = 11) ∧
      (columnSum g W) 2 ∈ [4,5,6,7,10,13,14,15,16] ∧
      5 ≤ K ∧ ((columnSum u K) 2 = 11 → 4 ≤ (columnSum u K) 3)) ∨
     ((columnSum g W) 1 = 2 ∧ (columnSum r W) 1 = 11 ∧ carry (columnSum v K) (K - 2) = 1 ∧
      4 ≤ K ∧ (columnSum u K) 2 = 15 ∧ (columnSum u K) 3 ∈ [10,11,14] ∧ (columnSum g W) 2 = 7 ∧
      ∃ (p : Nat → Nat) (P : Nat),
        Canonical (orbit 196 (t - 7)) p P ∧
        step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
        Canonical (step (orbit 196 (t - 7))) u K ∧
        (∀ i, i < K →
          nextColumns (columnSum p P) P i = (columnSum u K) i) ∧
        (4 ≤ P ∧ K = P+1 ∧ carry (columnSum p P) P = 1 ∧
          columnSum p P 0 = 10 ∧ columnSum p P 1 = 6 ∧ columnSum p P 2 = 9 ∧
          columnSum p P 3 + 9 = (columnSum u K) 3 ∧
          carry (columnSum p P) 1 = 1 ∧ carry (columnSum p P) 2 = 0 ∧
          carry (columnSum p P) 3 = 0 ∧ carry (columnSum p P) 4 = 0 ∧
          carry (columnSum p P) (P-1) = 0 ∧ carry (columnSum p P) (P-2) = 0 ∧
          carry (columnSum p P) (P-3) = 0)))) ∨
  (carry (columnSum v K) K = 1 ∧ W = K + 1 ∧
    (columnSum u K) 0 = 7 ∧ (columnSum v K) 0 = 14 ∧
    (  (((columnSum r W) 1) = 10 ∧ ((columnSum g W) 1) = 0 ∧
    ((((columnSum u K) 1) = 2 ∧ ((columnSum v K) 1) = 5 ∧ (carry (columnSum u K) (K - 2)) = 1) ∨
     (((columnSum u K) 1) = 7 ∧ ((columnSum v K) 1) = 14 ∧ (carry (columnSum u K) (K - 2)) = 0))) ∨
  (((columnSum r W) 1) = 11 ∧ ((columnSum g W) 1) = 2 ∧
    ((((columnSum u K) 1) = 3 ∧ ((columnSum v K) 1) = 6 ∧ (carry (columnSum u K) (K - 2)) = 0) ∨
     (((columnSum u K) 1) = 7 ∧ ((columnSum v K) 1) = 15 ∧ (carry (columnSum u K) (K - 2)) = 1))))))) :=
  full_leaf_zero_two_joined_history t L W d e g
    ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine

#print axioms Direct196Nongrowth.K3NotNineHighSecondAncestry.full_leaf_zero_two_joined_history
