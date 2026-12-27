import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 ≤ 8 ∨
      (columnSum d L 4 = 9 ∧ 8 ≤ L ∧ columnSum d L 6 ≤ 9 ∧
        ((columnSum d L 5 = 8 ∧ columnSum d L 6 = 3 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) = 0 ∧
          carry (R (columnSum d L) L) (L - 6) = 1 ∧
          carry (Q (columnSum d L) L) (L - 6) = 1 ∧
          Q (columnSum d L) L 3 = 9 ∧ Q (columnSum d L) L 4 = 9 ∧
          Q (columnSum d L) L 5 = 9 ∧ 9 ≤ Q (columnSum d L) L 6 ∧
          10 ≤ L ∧ ((columnSum d L 7 = 4 ∧
            (Q (columnSum d L) L 6 = 9 ∨ Q (columnSum d L) L 6 = 10)) ∨
          (columnSum d L 7 = 6 ∧ Q (columnSum d L) L 6 = 9) ∨
          (columnSum d L 7 = 7 ∧
            (Q (columnSum d L) L 6 = 9 ∨ Q (columnSum d L) L 6 = 10)) ∨
          (columnSum d L 7 = 8 ∧ Q (columnSum d L) L 6 = 10) ∨
          (columnSum d L 7 = 9 ∧
            (Q (columnSum d L) L 6 = 10 ∨ Q (columnSum d L) L 6 = 14)) ∨
          ((columnSum d L 7 = 10 ∨ columnSum d L 7 = 11) ∧
            Q (columnSum d L) L 6 = 11)) ∧
          (∃ (a p : Nat → Nat) (V W : Nat),
            Canonical (orbit 196 (t - 2)) a V ∧
            Canonical (orbit 196 (t - 1)) p W ∧
            8 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
            carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
            (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
            (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
            [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
              columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] =
              [9, 16, 11, 9, 7, 2, 9, columnSum d L 7 + 7] ∧
            [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
              columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] =
              [10, 6, 9, 1, 17, 9, 12, columnSum d L 7 - 3] ∧
            carry (columnSum p W) (W - 7) = 0)) ∨
         (columnSum d L 5 = 9 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) =
            carry (R (columnSum d L) L) (L - 6) ∧
          ((Q (columnSum d L) L 3 = 7 ∧
            Q (columnSum d L) L 4 = 17 ∧ Q (columnSum d L) L 5 = 17) ∨
           (Q (columnSum d L) L 3 = 9 ∧
            Q (columnSum d L) L 4 = 9 ∧ Q (columnSum d L) L 5 = 9))))) := by
  simpa only [P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation.EightNextCases] using
    P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
