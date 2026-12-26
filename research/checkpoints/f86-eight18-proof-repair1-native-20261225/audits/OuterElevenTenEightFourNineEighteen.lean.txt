import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false

/-- Literal full public type: original 17 binders / 14 premises and the explicit branch arrows.
No named finite support predicate remains in this audit statement. -/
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

    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →
    17 ≤ L ∧ Q (columnSum d L) L 6 = 10 ∧
    Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0 ∧
    ((columnSum d L 10 = 0 ∧ carry (columnSum d L) (L - 10) = 0 ∧
        Q (columnSum d L) L 9 = 5) ∨
     (columnSum d L 10 = 1 ∧ carry (columnSum d L) (L - 10) = 0 ∧
        (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6)) ∨
     ((columnSum d L 10 = 2 ∨ columnSum d L 10 = 3) ∧
        carry (columnSum d L) (L - 10) = 0 ∧ Q (columnSum d L) L 9 = 6) ∨
     (columnSum d L 10 = 9 ∧
        ((carry (columnSum d L) (L - 10) = 0 ∧
            (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6)) ∨
         (carry (columnSum d L) (L - 10) = 1 ∧ Q (columnSum d L) L 9 = 9)))) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 3 ∨ columnSum a V 9 = 12) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 9 ∧
      9 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 13 ∧
      columnSum d L 10 = columnSum p W 10 % 10 ∧
      carry (columnSum p W) (W - 10) = 1) := by
  exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen
