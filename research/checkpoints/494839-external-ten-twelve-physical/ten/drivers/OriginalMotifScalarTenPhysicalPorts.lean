import P196.OriginalMotifScalarTenPhysicalPorts
open P196.OriginalMotifScalarTenPhysicalPorts
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
set_option autoImplicit false
example : Nat → (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat := physicalPort10

example : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)),
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    physicalPort10 (mask10 g) e W 0=initialPort10 (mask10 g) ∧
      physicalPort10 (mask10 g) e W (S+1)=terminalPort10 (mask10 g) (d 0) :=
  packed_legal_ten_ports
#print axioms packed_legal_ten_ports
