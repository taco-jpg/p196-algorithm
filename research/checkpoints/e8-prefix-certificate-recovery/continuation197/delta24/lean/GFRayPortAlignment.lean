import CompactCheck
import P196.WidthIndexedFoldedMask.GFFourPhaseExteriorRay

/-!
Source-only interface comparison. No execution or kernel checking has
been performed for this module. The two closed decisions below compare
the original definitions; no exported trace is an axiom or an input.

This statement concerns stored projected witnesses. It does not produce
a finite center or identify their reverse carries with an actual row.
-/
namespace Rec0Rotation.GFRayPortAlignment

open P196.WidthIndexedFoldedMask.AlternatingReservoirInverse
open P196.WidthIndexedFoldedMask.GFFourPhaseExteriorRay

set_option autoImplicit false
set_option Elab.async false

/-- The moving cut in the new 140-column cap and its periodic suffix. -/
def cut (t : Nat) : Nat := 140 + (t + 3) / 4

/-- Read the stored state after the cap and the selected loop prefix.
The residue convention includes the final edge when the offset is 20. -/
def storedState (j r : Nat) : State :=
  let s := endState startState (capTrace j)
  if r = 0 then s
  else endState s ((loopTrace j).take ((r - 1) % 20 + 1))

/-- Each stored pair has the growing source in its second layer
and the following flat source in its first layer. -/
def storedLayer (t : Nat) : Layer :=
  let s := storedState ((t / 2) % 4) ((t + 3) / 4)
  if t % 2 = 0 then s.2 else s.1

/-- The delay selects the same low/reflected digit as Rec0Rotation.lag.
At phase zero it uses the low digit at the cut, not the stored high digit. -/
def storedPort (t : Nat) : W20Spatial.Port :=
  let s := storedLayer t
  let j := (t / 2) % 4
  let r := (t + 3) / 4
  let x := (inputWord (loopTrace j)).getD (r % 20) 0
  ⟨s.1, s.2.1,
    if t % 4 = 0 then (x + s.1) % 10
    else if t % 4 = 2 then s.2.2 else 0⟩

/-- The four loop words agree with the original even-phase bands,
with a ten-column cyclic rotation. This does not compare the caps. -/
theorem loop_inputs_rotated_ten :
    ∀ j : Fin 4,
      inputWord (loopTrace j.val) =
        (N76AssemblyMod11.outerBands.getD (2 * j.val) []).drop 10 ++
        (N76AssemblyMod11.outerBands.getD (2 * j.val) []).take 10 := by
  decide +kernel

/-- The exact eighty stored port triples match the original donor u=10.
This is a finite interface identity, not a physical realization theorem. -/
theorem stored_ports_eq_donor_ten :
    ∀ t : Fin 80,
      (storedPort t.val).lo = (Rec0Rotation.donorPort 10 t.val).lo ∧
      (storedPort t.val).hi = (Rec0Rotation.donorPort 10 t.val).hi ∧
      (storedPort t.val).delay = (Rec0Rotation.donorPort 10 t.val).delay := by
  decide +kernel

#print axioms loop_inputs_rotated_ten
#print axioms stored_ports_eq_donor_ten

end Rec0Rotation.GFRayPortAlignment
