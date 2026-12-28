import P196.Direct196Nongrowth.FPrefixTenSurvivingGParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
open P196.Direct196Nongrowth.FPrefixTenSurvivingGParents

set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (g f : Nat → Nat) (K M : Nat)
    (hg : Canonical (orbit n (t - 1)) g K)
    (hf : Canonical (orbit n t) f M) (hM : 5 ≤ M)
    (hWord : columnSum f M 0 = 12 ∧ columnSum f M 2 = 4 ∧
      columnSum f M 3 = 9 ∧ ((columnSum f M 1 = 7 ∧
       (columnSum f M 4 = 18 ∨ columnSum f M 4 = 14 ∨ columnSum f M 4 = 9 ∨ columnSum f M 4 = 16)) ∨
     (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9))) :
    (8 ≤ K ∧ carry (columnSum g K) K = 0 ∧ K = M ∧
      (∀ i, i < M → nextColumns (columnSum g K) K i = columnSum f M i) ∧
      (columnSum g K) 0 = 6 ∧ carry (columnSum g K) 1 = 0 ∧ carry (columnSum g K) 2 = 0 ∧
      backCarry (columnSum g K) K 1 = 0 ∧ backCarry (columnSum g K) K 3 = 0 ∧
      ((columnSum f M 1 = 7 ∧ (columnSum g K) 1 = 3 ∧ (columnSum g K) 2 = 12 ∧
        carry (columnSum g K) 3 = 1 ∧ backCarry (columnSum g K) K 2 = 1 ∧ backCarry (columnSum g K) K 4 = 0 ∧
        (((columnSum g K) 3 = 4 ∧ carry (columnSum g K) 4 = 0 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0))) ∨
         ((columnSum g K) 3 = 9 ∧ carry (columnSum g K) 4 = 1 ∧
          ((columnSum f M 4 = 18 ∧ (columnSum g K) 4 = 8 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 14 ∧ (columnSum g K) 4 = 6 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 4 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 9 ∧ (columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 0) ∨
           (columnSum f M 4 = 16 ∧ (columnSum g K) 4 = 7 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1))))) ∨
       (columnSum f M 1 = 16 ∧ columnSum f M 4 = 9 ∧ (columnSum g K) 1 = 8 ∧ (columnSum g K) 2 = 2 ∧ (columnSum g K) 3 = 4 ∧
        carry (columnSum g K) 3 = 0 ∧ carry (columnSum g K) 4 = 0 ∧
        backCarry (columnSum g K) K 2 = 0 ∧ backCarry (columnSum g K) K 4 = 1 ∧
        (((columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 0 ∧ backCarry (columnSum g K) K 5 = 1) ∨
         ((columnSum g K) 4 = 14 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 1))))) ∧
    wordPrefix (columnSum g K) 5 ≠ [6,8,2,4,14] ∧
    (columnSum f M 1 = 16 →
      columnSum f M 4 = 9 ∧
        (columnSum g K) 0 = 6 ∧ (columnSum g K) 1 = 8 ∧
        (columnSum g K) 2 = 2 ∧ (columnSum g K) 3 = 4 ∧ (columnSum g K) 4 = 9 ∧
        carry (columnSum g K) 1 = 0 ∧ carry (columnSum g K) 2 = 0 ∧
        carry (columnSum g K) 3 = 0 ∧ carry (columnSum g K) 4 = 0 ∧
        carry (columnSum g K) 5 = 0 ∧
        backCarry (columnSum g K) K 1 = 0 ∧ backCarry (columnSum g K) K 2 = 0 ∧
        backCarry (columnSum g K) K 3 = 0 ∧ backCarry (columnSum g K) K 4 = 1 ∧
        backCarry (columnSum g K) K 5 = 1) :=
  f_prefix_ten_surviving_g_parents n t hn ht g f K M hg hf hM hWord

#print axioms P196.Direct196Nongrowth.FPrefixTenSurvivingGParents.f_prefix_ten_surviving_g_parents
