import P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example :
    ∃ Q : Nat → Nat,
      let A := nextColumns Q 12
      let B := nextColumns A 13
      let S := nextColumns B 13
      Admissible 12 Q ∧
      Q 0 = 11 ∧ Q 1 = 0 ∧ Q 2 = 4 ∧ Q 3 = 14 ∧
      carry Q 12 = 1 ∧ carry A 13 = 0 ∧
      carry B 13 = 0 ∧ carry S 13 = 0 ∧
      (∀ i, i < 13 → S i ≤ 9) ∧
      (∀ i, i < 13 → output S i = output S (13-1-i)) ∧
      ¬ (Q 3 = 5 ∨ Q 3 = 9) :=
  P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample.whole_future_fourteen_counterexample

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample.whole_future_fourteen_counterexample

