import P196.Direct196Nongrowth.MHighFiveOGrandparents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.MHighFiveOGrandparents
set_option autoImplicit false
set_option Elab.async false

example (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (a m k : Nat → Nat) (A N M : Nat)
    (ha : Canonical (orbit n (t - 2)) a A)
    (hm : Canonical (orbit n (t - 1)) m N)
    (hk : Canonical (orbit n t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18)) :
    (9 ≤ M ∧ 9 ≤ N ∧ carry (columnSum m N) N = 0 ∧ N = M ∧
      nextWidth (columnSum m N) N = M ∧
      (∀ i, i < M → nextColumns (columnSum m N) N i = columnSum k M i) ∧
      columnSum m N 0 = 1 ∧ columnSum m N 1 = 1 ∧
      columnSum m N 2 = 2 ∧ columnSum m N 3 = 2 ∧
      carry (columnSum m N) 1 = 0 ∧ carry (columnSum m N) 2 = 0 ∧
      carry (columnSum m N) 3 = 0 ∧ carry (columnSum m N) 4 = 0 ∧
      carry (columnSum m N) 5 = 0 ∧
      backCarry (columnSum m N) N 1 = 0 ∧ backCarry (columnSum m N) N 2 = 0 ∧
      backCarry (columnSum m N) N 3 = 0 ∧ backCarry (columnSum m N) N 4 = 0 ∧
      ((columnSum k M 4 = 17 ∧ columnSum m N 4 = 8 ∧ backCarry (columnSum m N) N 5 = 1) ∨
       (columnSum k M 4 = 18 ∧ columnSum m N 4 = 9 ∧ backCarry (columnSum m N) N 5 = 0))) ∧
    ((9 ≤ N ∧ 8 ≤ A ∧ carry (columnSum a A) A = 1 ∧ N = A + 1 ∧
      nextWidth (columnSum a A) A = N ∧
      (∀ i, i < N → nextColumns (columnSum a A) A i = columnSum m N i) ∧
      (columnSum a A) 0 = 10 ∧ carry (columnSum a A) 1 = 1 ∧ backCarry (columnSum a A) A 5 ≤ 1 ∧
      (((columnSum a A) 1 = 0 ∧ carry (columnSum a A) 2 = 0 ∧ backCarry (columnSum a A) A 1 = 0 ∧
          (((columnSum a A) 2 = 2 ∧ carry (columnSum a A) 3 = 0 ∧ backCarry (columnSum a A) A 2 = 0) ∨
           ((columnSum a A) 2 = 11 ∧ carry (columnSum a A) 3 = 1 ∧ backCarry (columnSum a A) A 2 = 1))) ∨
       ((columnSum a A) 1 = 9 ∧ carry (columnSum a A) 2 = 1 ∧ backCarry (columnSum a A) A 1 = 1 ∧
          (columnSum a A) 2 = 11 ∧ carry (columnSum a A) 3 = 1 ∧ backCarry (columnSum a A) A 2 = 1)) ∧
      (((columnSum a A) 3 = 0 ∧ carry (columnSum a A) 4 = 0 ∧ backCarry (columnSum a A) A 3 = 0 ∧
          ((carry (columnSum a A) 5 = 0 ∧ backCarry (columnSum a A) A 4 = 0 ∧
              ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 8) ∨
               (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 9 ∧ backCarry (columnSum a A) A 5 = 0))) ∨
           (carry (columnSum a A) 5 = 1 ∧ backCarry (columnSum a A) A 4 = 1 ∧
              ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 17) ∨ (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 18))))) ∨
       ((columnSum a A) 2 = 11 ∧ (columnSum a A) 3 = 9 ∧ carry (columnSum a A) 4 = 1 ∧ backCarry (columnSum a A) A 3 = 1 ∧
          carry (columnSum a A) 5 = 1 ∧ backCarry (columnSum a A) A 4 = 1 ∧
          ((columnSum m N 4 = 8 ∧ (columnSum a A) 4 = 17) ∨ (columnSum m N 4 = 9 ∧ (columnSum a A) 4 = 18))))) ∧
    ((columnSum m N 4=8 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=17) ∨
      (columnSum m N 4=8 ∧ (columnSum a A) 1=9 ∧ (columnSum a A) 2=11 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=8) ∨
      (columnSum m N 4=9 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=9) ∨
      (columnSum m N 4=9 ∧ (columnSum a A) 1=0 ∧ (columnSum a A) 2=2 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=18) ∨
      (columnSum m N 4=9 ∧ (columnSum a A) 1=9 ∧ (columnSum a A) 2=11 ∧ (columnSum a A) 3=0 ∧ (columnSum a A) 4=9))) ∧
    (columnSum k M 4 = 17 →
      columnSum m N 4 = 8 ∧ backCarry (columnSum m N) N 5 = 1 ∧
      (((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 17) ∨
       ((columnSum a A) 1 = 9 ∧ (columnSum a A) 2 = 11 ∧
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 8))) ∧
    (columnSum k M 4 = 18 →
      columnSum m N 4 = 9 ∧ backCarry (columnSum m N) N 5 = 0 ∧
      (((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9) ∨
       ((columnSum a A) 1 = 0 ∧ (columnSum a A) 2 = 2 ∧
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 18) ∨
       ((columnSum a A) 1 = 9 ∧ (columnSum a A) 2 = 11 ∧
          (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9))) :=
  m_high_five_o_grandparents n t hn ht a m k A N M ha hm hk hM hWord

#print axioms P196.Direct196Nongrowth.MHighFiveOGrandparents.m_high_five_o_grandparents
