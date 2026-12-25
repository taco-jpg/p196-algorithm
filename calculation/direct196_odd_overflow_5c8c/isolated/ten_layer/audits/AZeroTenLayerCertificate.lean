import P196.Direct196Overflow.AZeroTenLayerCertificate
open Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

example : ∀ (m b : Nat) (_hc : Excluded m b)
    (i : Nat) (_hi : i < 11),
    checkRow (stepRow m b i) = true :=
  @Direct196Overflow.AZeroTenLayerStrip.finite_table_closed

example : ∀ (m b : Nat) (_hc : Excluded m b),
    frontier m b 11 = [] :=
  @Direct196Overflow.AZeroTenLayerStrip.frontier_eleven_empty

#print axioms Direct196Overflow.AZeroTenLayerStrip.finite_table_closed
#print axioms Direct196Overflow.AZeroTenLayerStrip.frontier_eleven_empty
