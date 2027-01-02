import Lean

/- Draft local certificate only. Not a decimal existence theorem.
   The actual kernel has not been run in the available environment. -/
namespace Rec0UnboundedGainDraft

structure Joint where
  l : Nat
  r : Nat
  v : Nat
  L : Nat
  R : Nat
  V : Nat
  deriving DecidableEq, Repr

structure Row where
  x : Nat
  y : Nat
  w : Nat
  ri : Nat
  Ri : Nat
  deriving Repr

def move (s : Joint) (p : Row) : Option Joint :=
  let dl := (p.x + s.l) % 10
  let dr := (p.x + p.ri) % 10
  let dL := (p.y + s.L) % 10
  let dR := (p.y + p.Ri) % 10
  if p.x ≤ 18 ∧ p.y ≤ 18 ∧ p.ri ≤ 1 ∧ p.Ri ≤ 1 ∧
      (p.x + p.ri) / 10 = s.r ∧ (p.y + p.Ri) / 10 = s.R ∧
      dl + dr = p.y ∧ dL + s.V = p.w then
    some ⟨(p.x + s.l) / 10, p.ri, dr, (p.y + s.L) / 10, p.Ri, dR⟩
  else none

def run : Option Joint → List Row → Option Joint
  | s, [] => s
  | none, _ :: _ => none
  | some s, p :: ps => run (move s p) ps

def seam : Joint := ⟨0, 1, 1, 0, 1, 2⟩

def block : List Row := [
  ⟨15, 11, 3, 1, 0⟩,
  ⟨9, 0, 2, 1, 0⟩,
  ⟨13, 7, 7, 0, 0⟩,
  ⟨1, 3, 10, 0, 0⟩,
  ⟨2, 5, 8, 1, 0⟩,
  ⟨11, 3, 8, 1, 1⟩,
  ⟨17, 15, 9, 0, 0⟩,
  ⟨4, 9, 5, 0, 0⟩,
  ⟨3, 7, 17, 1, 0⟩,
  ⟨12, 4, 11, 0, 0⟩,
  ⟨3, 8, 12, 1, 0⟩,
  ⟨11, 3, 11, 1, 0⟩,
  ⟨10, 1, 4, 0, 0⟩,
  ⟨1, 4, 5, 1, 0⟩,
  ⟨14, 8, 12, 0, 0⟩,
  ⟨0, 2, 10, 1, 0⟩,
  ⟨12, 5, 7, 1, 0⟩,
  ⟨11, 3, 8, 0, 0⟩,
  ⟨4, 9, 12, 0, 0⟩,
  ⟨0, 1, 10, 1, 1⟩
]

theorem blockReturns : run (some seam) block = some seam := by decide

theorem runAppend (s : Option Joint) (xs ys : List Row) :
    run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases s with
    | none =>
      cases xs <;> cases ys <;> rfl
    | some s =>
      simpa [run] using ih (move s x)

def repeats : Nat → List Row
  | 0 => []
  | n+1 => block ++ repeats n

theorem arbitrarySpatialRepeats (n : Nat) :
    run (some seam) (repeats n) = some seam := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeats, runAppend, blockReturns, ih]

end Rec0UnboundedGainDraft
