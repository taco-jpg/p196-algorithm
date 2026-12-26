import P196.Direct196Overflow.AZeroFullLowTrap
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingLow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WE = WF+1) (_hk : k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ LowTrapped (actualState WF f k) (actualState WE e k) :=
  Direct196Overflow.AZeroFullLowTrap.physical_successor_avoids_low_trap_growing

example : ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WE = nextWidth f WF) (_hk : k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ LowTrapped (actualState WF f k) (actualState WE e k) :=
  Direct196Overflow.AZeroFullLowTrap.physical_successor_avoids_low_trap_full

#print axioms Direct196Overflow.AZeroFullLowTrap.physical_successor_avoids_low_trap_growing
#print axioms Direct196Overflow.AZeroFullLowTrap.physical_successor_avoids_low_trap_full
