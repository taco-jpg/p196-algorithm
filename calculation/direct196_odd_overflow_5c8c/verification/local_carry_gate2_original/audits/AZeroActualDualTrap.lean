import P196.Direct196Overflow.AZeroActualDualTrap
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WF ≤ WE) (_hk : 2*k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ AZeroAbsorbingHigh.HighTrapped
      (actualState WF f k) (actualState WE e k) :=
  @AZeroActualDualTrap.physical_successor_avoids_high_trap

example : ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WF ≤ WE) (_hk : 2*k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ AZeroAbsorbingLow.LowTrapped
      (actualState WF f k) (actualState WE e k) :=
  @AZeroActualDualTrap.physical_successor_avoids_low_trap

#print axioms AZeroActualDualTrap.physical_successor_avoids_high_trap
#print axioms AZeroActualDualTrap.physical_successor_avoids_low_trap
