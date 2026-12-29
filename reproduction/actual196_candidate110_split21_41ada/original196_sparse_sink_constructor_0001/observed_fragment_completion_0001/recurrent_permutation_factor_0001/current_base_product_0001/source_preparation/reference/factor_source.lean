import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
# Six-state recurrent permutation coordinate

This module defines one prospective coordinate for a refinement of the
already recorded 2916-state table. It proves only eight closed word-pair
separations. The coordinate's final predicate is constantly false: this is
not a decimal-196 certificate, a passing safety/Horn premise, or a claim
that any product saturation succeeds.

Letter-uniform permutation covers are existing repository methodology.
The particular six-state action and its adaptation to the recorded table
are the proposed candidate here. No generic product-DFA API is duplicated.
-/

namespace Agent104.DFASafety.Original196RecurrentPermutationFactor0001

open Agent107.FoldedDFA

/-- The first involution on the six coordinate states. -/
def actionA (g : Fin 6) : Fin 6 :=
  match g.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

/-- The second involution; it does not commute with actionA. -/
def actionB (g : Fin 6) : Fin 6 :=
  match g.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 5
  | 4 => 1
  | _ => 3

/-- A on {1,10}, B on {4,6,12,13}, identity on every other Nat.
The legal pair alphabet remains 0,...,18 in the future full constructor. -/
def phaseStep (g : Fin 6) (symbol : Nat) : Fin 6 :=
  if symbol = 1 ∨ symbol = 10 then actionA g
  else if symbol = 4 ∨ symbol = 6 ∨ symbol = 12 ∨ symbol = 13 then actionB g
  else g

/-- A coordinate automaton only, with no accepted terminal label. -/
def factorDFA : DFA 6 where
  positive := by decide
  step := phaseStep
  final := fun _ _ => false

def phaseRun (xs : List Nat) : Fin 6 :=
  factorDFA.run factorDFA.start xs

private theorem actionA_twice : ∀ g : Fin 6, actionA (actionA g) = g := by
  decide

private theorem actionB_twice : ∀ g : Fin 6, actionB (actionB g) = g := by
  decide

private theorem generator_order_is_visible :
    phaseRun [1, 4] ≠ phaseRun [4, 1] := by
  change (4 : Fin 6) ≠ (3 : Fin 6)
  decide

/-- The first input alias from the original run-separation clause. -/
theorem first_alias_input_separated :
    phaseRun [1, 7, 11, 10] ≠ phaseRun [5, 12, 5] := by
  change (0 : Fin 6) ≠ (2 : Fin 6)
  decide

/-- The first image/bad alias from the same clause. -/
theorem first_alias_image_separated :
    phaseRun [11, 4, 11] ≠ phaseRun [11, 0, 0, 11] := by
  change (2 : Fin 6) ≠ (0 : Fin 6)
  decide

/-- The next recorded input alias; no old-table equality is assumed. -/
theorem second_alias_input_separated :
    phaseRun [2, 15, 3, 2] ≠ phaseRun [5, 13, 5] := by
  change (0 : Fin 6) ≠ (2 : Fin 6)
  decide

/-- The corresponding recorded image/bad alias. -/
theorem second_alias_image_separated :
    phaseRun [11, 6, 11] ≠ phaseRun [11, 0, 11, 11] := by
  change (2 : Fin 6) ≠ (0 : Fin 6)
  decide

/-- The input alias exposed by the saved sparse trial0003. -/
theorem third_alias_input_separated :
    phaseRun [5, 10, 7, 4] ≠ phaseRun [5, 15, 5] := by
  change (4 : Fin 6) ≠ (0 : Fin 6)
  decide

/-- The corresponding recorded image/bad alias. -/
theorem third_alias_image_separated :
    phaseRun [11, 10, 11] ≠ phaseRun [11, 11, 0, 11] := by
  change (1 : Fin 6) ≠ (0 : Fin 6)
  decide

/-- The equal-length-five input alias from the tail obstruction source. -/
theorem length_five_input_separated :
    phaseRun [7, 16, 14, 6, 1] ≠ phaseRun [5, 15, 15, 15, 5] := by
  change (3 : Fin 6) ≠ (0 : Fin 6)
  decide

/-- The equal-length-five image/bad alias from the same source. -/
theorem length_five_image_separated :
    phaseRun [11, 11, 12, 11, 11] ≠ phaseRun [11, 0, 0, 0, 11] := by
  change (2 : Fin 6) ≠ (0 : Fin 6)
  decide

#print axioms first_alias_input_separated
#print axioms first_alias_image_separated
#print axioms second_alias_input_separated
#print axioms second_alias_image_separated
#print axioms third_alias_input_separated
#print axioms third_alias_image_separated
#print axioms length_five_input_separated
#print axioms length_five_image_separated

end Agent104.DFASafety.Original196RecurrentPermutationFactor0001
