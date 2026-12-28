import P196.Direct196Nongrowth.EPrefixForcedGrowing

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open P196.Direct196Nongrowth.EPrefixForcedGrowing
set_option autoImplicit false

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0 = 1) : nextColumns q N 1 ≤ 10 :=
  one_head_second_le_ten q N hq hN h0

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (f e : Nat → Nat) (M L : Nat)
    (hf : Canonical (orbit n (t - 1)) f M)
    (he : Canonical (orbit n t) e L) (hL : 5 ≤ L)
    (hWord : columnSum e L 0 = 3 ∧ columnSum e L 1 = 10 ∧
      columnSum e L 2 = 11 ∧ columnSum e L 3 = 14 ∧
      (columnSum e L 4 = 8 ∨ columnSum e L 4 = 4 ∨
       columnSum e L 4 = 9 ∨ columnSum e L 4 = 6)) :
    8 ≤ M ∧ carry (columnSum f M) M = 1 ∧ L = M + 1 ∧
      (∀ i, i < L → nextColumns (columnSum f M) M i = columnSum e L i) ∧
      (columnSum f M) 0 = 12 ∧ (columnSum f M) 2 = 4 ∧ (columnSum f M) 3 = 9 ∧
      carry (columnSum f M) 1 = 1 ∧ carry (columnSum f M) 3 = 0 ∧ carry (columnSum f M) 4 = 0 ∧
      backCarry (columnSum f M) M 2 = 0 ∧ backCarry (columnSum f M) M 3 = 1 ∧
      backCarry (columnSum f M) M 4 = 1 ∧ backCarry (columnSum f M) M 5 ≤ 1 ∧
      (((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∨
       ((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1)) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1)) :=
  e_prefix_forces_growing_predecessor n t hn ht f e M L hf he hL hWord

#print axioms P196.Direct196Nongrowth.EPrefixForcedGrowing.one_head_second_le_ten
#print axioms P196.Direct196Nongrowth.EPrefixForcedGrowing.e_prefix_forces_growing_predecessor
