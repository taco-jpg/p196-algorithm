import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Original-forward scalar continuation only.
The actual incoming-history attachment is not asserted by this file. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

def IncomingTest (u W X a b : Nat) : Prop :=
  let g := forwardPrefix [5,9,4+4*u,W,X] a
  let d := forwardPrefix g b
  g.take 3=[10,18,8+9*u] ∧ d=[1,10,17,9,11]

def ExactSourceAndCuts (u W X a b : Nat) : Prop :=
  (u=0 ∧ W=0 ∧ (X=9 ∨ X=14) ∧ a=1 ∧ b=1) ∨
  (u=1 ∧ W=10 ∧ X=14 ∧ a=0 ∧ b=1)

theorem exact_incoming_four_four_sources
    (u : Fin 2) (W X : Fin 19) (a b : Fin 2)
    (hit : IncomingTest u.val W.val X.val a.val b.val) :
    ExactSourceAndCuts u.val W.val X.val a.val b.val := by
  have complete : ∀ (u : Fin 2) (W X : Fin 19) (a b : Fin 2),
      IncomingTest u.val W.val X.val a.val b.val →
      ExactSourceAndCuts u.val W.val X.val a.val b.val := by
    unfold IncomingTest ExactSourceAndCuts
    decide
  exact complete u W X a b hit

#print axioms exact_incoming_four_four_sources
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
