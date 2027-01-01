import P196.Agent107FoldedTransducer.Agent107TransducerDefs

set_option maxHeartbeats 2000000

namespace Agent107.FoldedTransducer.CarryParityFactor

open DecimalDigits FoldedDecimal DecimalMass

/-- The exact eight-state quotient of the fixed 66-summary construction. -/
def transitionTable : List (List (Fin 8)) := [
  [0, 1, 2],
  [0, 0, 3],
  [0, 4, 2],
  [5, 6, 3],
  [5, 2, 2],
  [5, 7, 3],
  [0, 3, 3],
  [5, 5, 2]]

def finishTable : List (List Bool) := [
  [false, false, true],
  [false, false, false],
  [false, false, true],
  [true, true, false],
  [false, true, true],
  [true, true, false],
  [true, false, false],
  [true, true, true]]

def letterClass (a : Nat) : Nat :=
  if a < 9 then 0 else if a = 9 then 1 else 2

def next (s : Fin 8) (a : Nat) : Fin 8 :=
  ((transitionTable.getD s.val []).getD (letterClass a) 0)

def prefixState (w : Word) : Fin 8 :=
  w.pairs.foldl next 0

def observerBit (w : Word) : Bool :=
  let slot := match w.center with
    | none => 0
    | some a => if a < 9 then 1 else 2
  (finishTable.getD (prefixState w).val []).getD slot false

def coefficients (w : Word) : List Nat :=
  w.pairs ++ w.center.toList ++ w.pairs.reverse

def columns (w : Word) (i : Nat) : Nat :=
  (coefficients w).getD i 0

def width (w : Word) : Nat := (coefficients w).length

def firstInput : Word := ⟨[15, 8, 15, 4, 7, 9, 7], none⟩
def firstAlias : Word := ⟨[15, 4, 11, 8, 11, 9, 7], none⟩
def secondInput : Word := ⟨[16, 17, 1, 5, 10, 2, 2, 11], none⟩
def secondAlias : Word := ⟨[10, 18, 4, 18, 0, 9, 13, 10], none⟩

/-- Exact original carry counts, not parity inferred from an abstract path. -/
theorem fixed_original_carry_counts :
    carryCount (columns firstInput) (width firstInput) = 4 ∧
    carryCount (columns firstAlias) (width firstAlias) = 7 ∧
    carryCount (columns secondInput) (width secondInput) = 8 ∧
    carryCount (columns secondAlias) (width secondAlias) = 11 := by
  decide

/-- The fixed deterministic factor separates both saved switch inputs. -/
theorem fixed_prefix_states :
    prefixState firstInput = 0 ∧ prefixState firstAlias = 5 ∧
    prefixState secondInput = 2 ∧ prefixState secondAlias = 3 := by
  decide

/-- The exact observed parity bits differ at both proposed substitutions. -/
theorem fixed_switch_separation :
    observerBit firstInput = false ∧ observerBit firstAlias = true ∧
    observerBit secondInput = false ∧ observerBit secondAlias = true := by
  decide

#print axioms fixed_original_carry_counts
#print axioms fixed_prefix_states
#print axioms fixed_switch_separation

end Agent107.FoldedTransducer.CarryParityFactor
