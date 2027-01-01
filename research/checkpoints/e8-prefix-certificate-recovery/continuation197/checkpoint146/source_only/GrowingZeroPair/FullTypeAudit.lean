import CompactGrowingZeroPair

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactGrowingZeroPair
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactGrowingZeroPair.growing_zero_pair_no_terminal_cap
#print Rec0Rotation.CompactGrowingZeroPair.growing_zero_pair_no_terminal_cap

example
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hi : i.val%4=2) (hp : GrowingZeroPair p i) :
    ¬ Joined cs p (fun k => portFamily k.val (E k)) := by
  exact Rec0Rotation.CompactGrowingZeroPair.growing_zero_pair_no_terminal_cap
    E cs p i hi hp

#print axioms Rec0Rotation.CompactGrowingZeroPair.growing_zero_pair_no_terminal_cap
