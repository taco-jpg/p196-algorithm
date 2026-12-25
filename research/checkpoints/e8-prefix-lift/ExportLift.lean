import P196.NeutralNineCap.EightBulkPrefixLift
import Lean

/-! Computational exporter for one refinement of the already saved graph.
Input rows are [phase, coefficients..., actual deeper bit].
This program evaluates definitions; it asserts no finite census theorem. -/
open Lean
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def checked {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok x => pure x
  | .error message => throw (IO.userError message)

private def referenceRows (depth : Nat) : List (List Nat) :=
  (List.range 304).map (fun t =>
    [t] ++ (word t).take depth ++
      [exitCarry ((word t).drop depth).reverse
        (NeutralNineCap.EightBulkRotation.highIn t)])

def main (args : List String) : IO UInt32 := do
  let filename ← match args with
    | [filename] => pure filename
    | _ => throw (IO.userError "Expected exactly one candidate JSON path")
  let input ← checked (Json.parse (← IO.FS.readFile filename))
  let depth ← checked (input.getObjValAs? Nat "depth")
  if depth < 1 ∨ 8 < depth then
    throw (IO.userError "This exporter supports prefix depths1 through8")
  let rows ← checked (input.getObjValAs? (Array (Array Nat)) "rows")
  let mut outputs : Array (List Nat) := #[]
  for row in rows do
    if row.size ≠ depth+2 then
      throw (IO.userError "Candidate row length mismatch")
    let t := row[0]!
    let bit := row[depth+1]!
    let cells := (row.extract 1 (depth+1)).toList
    if 304 ≤ t ∨ 1 < bit ∨ cells.any (fun x => decide (18 < x)) = true then
      throw (IO.userError "Candidate row outside the stated finite domain")
    outputs := outputs.push (prefixFrame (rightFrameAt t) (word t++cells) bit)
  let result := Json.mkObj [
    ("schema",toJson (1:Nat)),
    ("depth",toJson depth),
    ("input_rows",toJson rows.size),
    ("rows",toJson outputs),
    ("reference",toJson (referenceRows depth))]
  IO.println result.compress
  pure 0
