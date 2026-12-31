import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
set_option autoImplicit false

example
    (u : Fin 2) (W X : Fin 19) (a b : Fin 2)
    (hit : IncomingTest u.val W.val X.val a.val b.val) :
    ExactSourceAndCuts u.val W.val X.val a.val b.val :=
  exact_incoming_four_four_sources u W X a b hit

#print axioms exact_incoming_four_four_sources

example (u W X a b : Nat) :
    IncomingTest u W X a b =
  (
    let g := forwardPrefix [5,9,4+4*u,W,X] a
    let d := forwardPrefix g b
    g.take 3=[10,18,8+9*u] ∧ d=[1,10,17,9,11]
  ) := by
  rfl

#print IncomingTest

example (u W X a b : Nat) :
    ExactSourceAndCuts u W X a b =
  (
    (u=0 ∧ W=0 ∧ (X=9 ∨ X=14) ∧ a=1 ∧ b=1) ∨
    (u=1 ∧ W=10 ∧ X=14 ∧ a=0 ∧ b=1)
  ) := by
  rfl

#print ExactSourceAndCuts

