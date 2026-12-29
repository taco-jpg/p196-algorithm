import P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (ht : 6 ≤ t)
    (p a m k : Nat → Nat) (P A N M : Nat)
    (hp : Canonical (orbit 196 (t - 3)) p P)
    (ha : Canonical (orbit 196 (t - 2)) a A)
    (hm : Canonical (orbit 196 (t - 1)) m N)
    (hk : Canonical (orbit 196 t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18)) :
    (
      (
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
                  (columnSum a A) 3 = 0 ∧ (columnSum a A) 4 = 9)))
          ) ∧
          (
            (
              5 ≤ P ∧ carry (columnSum p P) P = 0 ∧ P = A ∧
                nextWidth (columnSum p P) P = A ∧
                (∀ i, i < A → nextColumns (columnSum p P) P i = columnSum a A i) ∧
                columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                carry (columnSum p P) 1 = 0 ∧ carry (columnSum p P) 2 = 0 ∧
                carry (columnSum p P) 3 = 1 ∧ carry (columnSum p P) 4 = 1 ∧
                carry (columnSum p P) 5 = 1 ∧
                backCarry (columnSum p P) P 1 = 0 ∧
                backCarry (columnSum p P) P 2 = 1 ∧
                backCarry (columnSum p P) P 3 = 1 ∧
                backCarry (columnSum p P) P 4 = 1 ∧
                ((columnSum a A 4 = 8 ∧ columnSum p P 4 = 13 ∧
                    backCarry (columnSum p P) P 5 = 1) ∨
                 (columnSum a A 4 = 9 ∧ columnSum p P 4 = 14 ∧
                    backCarry (columnSum p P) P 5 = 0))
            ) ∨
            (
              let q := columnSum p P
              let u := columnSum a A
              9 ≤ A ∧ 8 ≤ P ∧ carry q P=1 ∧ A=P+1 ∧ nextWidth q P=A ∧
              (∀ i, i<A → nextColumns q P i=u i) ∧
              q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
              carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
              backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
              backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
              ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
               (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
               (u 4=18 ∧ q 4=8 ∧ carry q 5=0))
            )
          ) ∧
          (columnSum k M 4 = 17 →
            (columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 13 ∧ carry (columnSum p P) P = 0) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1)) ∧
          (columnSum k M 4 = 18 →
            (columnSum p P 0 = 5 ∧ columnSum p P 1 = 4 ∧
                columnSum p P 2 = 15 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 14 ∧ carry (columnSum p P) P = 0) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
             (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
                columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
                columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1))
    ) ∧
    (
      let q := columnSum p P
          let u := columnSum a A
          9 ≤ A ∧ 8 ≤ P ∧ carry q P=1 ∧ A=P+1 ∧ nextWidth q P=A ∧
          (∀ i, i<A → nextColumns q P i=u i) ∧
          q 0=9 ∧ q 1=10 ∧ q 2=10 ∧ q 3=9 ∧
          carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=1 ∧ carry q 4=1 ∧
          backCarry q P 1=1 ∧ backCarry q P 2=1 ∧
          backCarry q P 3=0 ∧ backCarry q P 4=0 ∧ backCarry q P 5≤1 ∧
          ((u 4=9 ∧ q 4=9 ∧ carry q 5=1 ∧ backCarry q P 5=0) ∨
           (u 4=17 ∧ q 4=7 ∧ carry q 5=0) ∨
           (u 4=18 ∧ q 4=8 ∧ carry q 5=0))
    ) ∧
    (
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
            (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
              columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
              columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1)
    ) ∧
    (columnSum k M 4 = 17 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1)) ∧
    (columnSum k M 4 = 18 →
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1)) := by
  exact P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents.decimal196_m_high_three_p_nine_parents t ht p a m k P A N M hp ha hm hk hM hWord

example
    (t : Nat) (ht : 6 ≤ t)
    (p a m k : Nat → Nat) (P A N M : Nat)
    (hp : Canonical (orbit 196 (t - 3)) p P)
    (ha : Canonical (orbit 196 (t - 2)) a A)
    (hm : Canonical (orbit 196 (t - 1)) m N)
    (hk : Canonical (orbit 196 t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18))
    (hSeventeen : columnSum k M 4 = 17) :
    (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 7 ∧ carry (columnSum p P) P = 1) := by
  exact (P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents.decimal196_m_high_three_p_nine_parents t ht p a m k P A N M hp ha hm hk hM hWord).2.2.2.1 hSeventeen

example
    (t : Nat) (ht : 6 ≤ t)
    (p a m k : Nat → Nat) (P A N M : Nat)
    (hp : Canonical (orbit 196 (t - 3)) p P)
    (ha : Canonical (orbit 196 (t - 2)) a A)
    (hm : Canonical (orbit 196 (t - 1)) m N)
    (hk : Canonical (orbit 196 t) k M) (hM : 5 ≤ M)
    (hWord : columnSum k M 0 = 2 ∧ columnSum k M 1 = 2 ∧
      columnSum k M 2 = 4 ∧ columnSum k M 3 = 4 ∧
      (columnSum k M 4 = 17 ∨ columnSum k M 4 = 18))
    (hEighteen : columnSum k M 4 = 18) :
    (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 9 ∧ carry (columnSum p P) P = 1) ∨
      (columnSum p P 0 = 9 ∧ columnSum p P 1 = 10 ∧
        columnSum p P 2 = 10 ∧ columnSum p P 3 = 9 ∧
        columnSum p P 4 = 8 ∧ carry (columnSum p P) P = 1) := by
  exact (P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents.decimal196_m_high_three_p_nine_parents t ht p a m k P A N M hp ha hm hk hM hWord).2.2.2.2 hEighteen

#print axioms P196.Direct196Nongrowth.MHighAllTime196ThreePNineParents.decimal196_m_high_three_p_nine_parents
