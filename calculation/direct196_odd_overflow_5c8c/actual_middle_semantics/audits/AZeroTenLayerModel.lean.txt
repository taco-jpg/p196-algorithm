import P196.Direct196Overflow.AZeroTenLayerModel
open Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

example : ∀ (spec : Spec) (s t : Node)
    (a : Nat) (xs : List Nat) (_ha : a ≤ 18)
    (_h : RawColumn spec.fixed s.ports t.ports (a :: xs))
    (_hr : t.route ∈ routeChoices spec.routeActive s.route
      ((a :: xs).getD 5 0)),
    t ∈ nexts spec s :=
  @Direct196Overflow.AZeroTenLayerStrip.column_next_complete

example : ∀ {slots : List (Option Nat)}
    {ss ts : List FState} {xs : List Nat}
    (_h : RawColumn slots ss ts xs),
    (ts,xs) ∈ advance ss slots (xs.headD 0) :=
  @Direct196Overflow.AZeroTenLayerStrip.raw_column_advance_complete

#print axioms Direct196Overflow.AZeroTenLayerStrip.column_next_complete
#print axioms Direct196Overflow.AZeroTenLayerStrip.raw_column_advance_complete
