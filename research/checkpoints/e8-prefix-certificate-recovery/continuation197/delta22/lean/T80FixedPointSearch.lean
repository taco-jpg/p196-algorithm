import CompactCheck

/-!
Source-only deterministic companion for the original Rec0 T80 search.
This file was not compiled or executed when prepared.
Only the original compactRun and compactCheck evaluate the core map.
Compatible cycles longer than one are diagnostics, not compactCheck witnesses.
A future positive literal requires its own original-check proof before
directly applying Rec0Rotation.compact_seed; no such theorem is asserted here.
-/
namespace Rec0Rotation.T80FixedPointSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

def modulus : Nat := 4294967296

def nextLCG (s : Nat) : Nat :=
  (1664525 * s + 1013904223) % modulus

private def randomHalf : Nat → Nat → List Nat × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let s' := nextLCG s
      let tail := randomHalf k s'
      (s' % 19 :: tail.1, tail.2)

private def constantValue : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 9
  | 3 => 12
  | _ => 18

def symmetricSeed (n trial s : Nat) : List Nat × Nat :=
  let h := if trial < 5 then
      (List.replicate ((n + 1) / 2) (constantValue trial), s)
    else randomHalf ((n + 1) / 2) s
  (h.1 ++ (h.1.take (n / 2)).reverse, h.2)

private def seenIndex (C : List Nat) :
    List (List Nat × Bool) → Option Nat
  | [] => none
  | (D, _) :: rest =>
      if C = D then some 0
      else (seenIndex C rest).map Nat.succ

structure TrialResult where
  maps : Nat
  outcome : String
  cycleLength : Nat := 0
  compatibleCycle : Bool := false
  originalCheck : Bool := false
  candidate : Option (List Nat) := none
  deriving Repr

private def iterate (u : Nat) :
    Nat → Nat → List Nat → List (List Nat × Bool) → TrialResult
  | 0, it, _, _ =>
      { maps := it, outcome := "ITERATION_LIMIT" }
  | fuel + 1, it, C, history =>
      match seenIndex C history with
      | some first =>
          let len := it - first
          { maps := it
            outcome := if len = 1 then "FIXED_POINT" else "CYCLE"
            cycleLength := len
            compatibleCycle := (history.drop first).all (fun entry => entry.2) }
      | none =>
          let R := Rec0Rotation.compactRun u C 80
          if R.2 && decide (R.1 = C) then
            if Rec0Rotation.compactCheck u C then
              { maps := it + 1
                outcome := "POSITIVE_COMPACT_CHECK"
                cycleLength := 1
                compatibleCycle := true
                originalCheck := true
                candidate := some C }
            else
              { maps := it + 1, outcome := "INTERNAL_CHECK_MISMATCH" }
          else
            iterate u fuel (it + 1) R.1 (history ++ [(C, R.2)])

def runTrial (u : Nat) (C : List Nat) : TrialResult :=
  iterate u 128 0 C []

def widths : List Nat := [11, 12, 13, 16, 20, 24, 32, 40]

def runBatch : IO Unit := do
  let mut rng : Nat := 19722001 % modulus
  let mut starts : Nat := 0
  let mut maps : Nat := 0
  let mut positives : Nat := 0
  let mut compatibleLongCycles : Nat := 0
  for n in widths do
    for u in List.range 20 do
      for trial in List.range 8 do
        let seed := symmetricSeed n trial rng
        rng := seed.2
        let result := runTrial u seed.1
        starts := starts + 1
        maps := maps + result.maps
        if result.originalCheck then
          positives := positives + 1
        if result.compatibleCycle && decide (1 < result.cycleLength) then
          compatibleLongCycles := compatibleLongCycles + 1
        IO.println s!"n={n} u={u} trial={trial} {reprStr result}"
  IO.println s!"starts={starts} maps={maps} rngFinal={rng} positives={positives} compatibleLongCycles={compatibleLongCycles}"
  IO.println "Exploratory output only; no nonexistence conclusion or theorem certificate."

end Rec0Rotation.T80FixedPointSearch

def main : IO Unit := Rec0Rotation.T80FixedPointSearch.runBatch
