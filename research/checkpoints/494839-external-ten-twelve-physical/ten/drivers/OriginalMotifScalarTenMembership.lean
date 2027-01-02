import P196.OriginalMotifScalarTenMembership
open P196.OriginalMotifScalarTenMembership
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarTenPhysicalPorts
open P196.OriginalMotifScalarTenPortDecode

set_option autoImplicit false
example
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0)
    (hlast : bit10 (mask10 g) 9=1) (i : Nat) (hi : i≤S) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let m := mask10 g
    physicalPort10 m e W (i+1)∈tenForward m (physicalPort10 m e W i) :=
  packed_ten_spatial_membership S x y d g hS h hx hy hd hlast i hi
#print axioms packed_ten_spatial_membership
