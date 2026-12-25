import P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor

open DecimalDigits FoldedDecimal

example (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K)
    (hU0 : nextColumns P K 0 = 1)
    (hU1 : nextColumns P K 1 = 7)
    (hU2 : nextColumns P K 2 = 10)
    (hU3 : nextColumns P K 3 ≤ 3) :
    carry P K = 1 ∧ nextColumns P K 3 = 3 ∧
    P 0 = 10 ∧ (P 1 = 6 ∨ P 1 = 15) ∧
    P 2 = 13 ∧ P 3 = 9 ∧ carry P (K-4) = 0 :=
  P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor.actual_predecessor_fourth_three
    P K hP hK hU0 hU1 hU2 hU3

#print P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor.actual_predecessor_fourth_three
#print axioms P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor.actual_predecessor_fourth_three
