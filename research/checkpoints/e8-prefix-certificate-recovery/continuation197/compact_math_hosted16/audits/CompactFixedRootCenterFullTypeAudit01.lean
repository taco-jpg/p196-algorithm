import CompactFixedRootCenter

set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Rec0Rotation
open Rec0Rotation.CompactFixedRootCenter

example : centerRow 0 = [0,9,16,9,0] := rfl
example : centerRow 1 = [10,6,6,10] := rfl
example : centerRow 2 = [0,13,13,0] := rfl
example : centerRow 3 = [10,4,8,4,10] := rfl
example : rootPort 0 = ({ lo := 1, hi := 0, delay := 1 } : W20Spatial.Port) := rfl
example : rootPort 1 = ({ lo := 0, hi := 1, delay := 0 } : W20Spatial.Port) := rfl
example : rootPort 2 = ({ lo := 1, hi := 0, delay := 9 } : W20Spatial.Port) := rfl
example : rootPort 3 = ({ lo := 0, hi := 1, delay := 0 } : W20Spatial.Port) := rfl

example (t : Nat) :
    compactOK t (rootPort t) (centerRow t) = true ∧
    compactStep t (rootPort t) (centerRow t) = centerRow (t+1) :=
  root_center_step t
example (t : Nat) :
    centerRow (t+4) = centerRow t ∧ rootPort (t+4) = rootPort t :=
  root_center_period t

#print Rec0Rotation.CompactFixedRootCenter.root_center_step
#print Rec0Rotation.CompactFixedRootCenter.root_center_period
#print axioms Rec0Rotation.CompactFixedRootCenter.root_center_step
#print axioms Rec0Rotation.CompactFixedRootCenter.root_center_period
