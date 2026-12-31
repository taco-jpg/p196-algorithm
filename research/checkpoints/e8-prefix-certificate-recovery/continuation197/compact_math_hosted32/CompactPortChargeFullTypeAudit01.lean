import CompactPortCharge
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactPortCharge
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) (p q : Port) (x y : Nat)
    (h : Step t p x y q) :
    (y : Int)-2*(x : Int) =
      (p.lo : Int)-10*(p.hi : Int)-10*(q.lo : Int)+(q.hi : Int) +
        delta t*((p.delay : Int)-(q.delay : Int)) :=
  step_balance t p q x y h

example (p q : Profile) (x : Column)
    (h : Link p x q) :
    charge q-charge p+9*crossCarry p q =
      (((2^240 : Nat) : Int)-1)*(x 0 : Int) :=
  link_weighted_balance p q x h

example (p q : Profile) (x : Column)
    (h : Link p x q) :
    charge p%9=charge q%9 :=
  link_charge_mod_nine p q x h

example (n : Nat)
    (P : Nat → Profile) (X : Nat → Column)
    (h : ∀ r, r<n → Link (P r) (X r) (P (r+1))) :
    charge (P 0)%9=charge (P n)%9 :=
  finite_cap_charge_mod_nine n P X h

example :
    weighted (fun t => portWeight t
      (CompactSpatialTwelveRing.ringPort ⟨t%12,by omega⟩ 0)) 12 = -6282 ∧
    charge (CompactSpatialTwelveRing.ringProfile 0)%9=0 :=
  ring_cut_zero_charge

#print Rec0Rotation.CompactPortCharge.step_balance
#print Rec0Rotation.CompactPortCharge.link_weighted_balance
#print Rec0Rotation.CompactPortCharge.link_charge_mod_nine
#print Rec0Rotation.CompactPortCharge.finite_cap_charge_mod_nine
#print Rec0Rotation.CompactPortCharge.ring_cut_zero_charge
#print axioms Rec0Rotation.CompactPortCharge.step_balance
#print axioms Rec0Rotation.CompactPortCharge.link_weighted_balance
#print axioms Rec0Rotation.CompactPortCharge.link_charge_mod_nine
#print axioms Rec0Rotation.CompactPortCharge.finite_cap_charge_mod_nine
#print axioms Rec0Rotation.CompactPortCharge.ring_cut_zero_charge
