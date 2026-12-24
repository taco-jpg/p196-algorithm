import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourFrames

/-! Explicit resetting endpoint words for the original fixture. These are
two-coefficient caps; the middle word is not pinned to the old LEFT6/RIGHT5
controls. The existing frame table is imported without recomputation. -/
namespace N228GuardedCaps

open N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def frame (t : Nat) : Frame := frames.getD t (actualFrame 0)

def headCap (t : Nat) : Nat × Nat :=
  match t with
  | 7 => (8, 1)
  | 15 => (11, 1)
  | 22 => (6, 0)
  | 30 => (0, 0)
  | 37 => (8, 0)
  | 45 => (8, 0)
  | 53 => (9, 0)
  | 60 => (9, 0)
  | 68 => (7, 0)
  | 75 => (6, 0)
  | _ => if (frame t).prefix0 then (0, 0) else (10, 0)

def tailCap (f : Frame) : Nat :=
  if f.move = 0 ∧ f.highLeft0 ≠ [] then
    f.targetRight.headD 0 - f.lowHead0.headD 0 - f.highIn
  else 0

def highExit (h b : Nat) : Nat := (h + b) / 10
def highPad (f : Frame) (h b : Nat) : List Nat :=
  if highExit h b = 0 then f.highLeft0 else f.highLeft1

def firstValue (f : Frame) (h b : Nat) : Nat :=
  (h + f.lowIn) % 10 +
    if highPad f h b = [] then (h + b) % 10 else (highPad f h b).headD 0

def lastValue (f : Frame) (z : Nat) : Nat :=
  f.lowHead0.headD 0 + if f.highRight0 = [] then z + f.highIn else f.highRight0.headD 0

def CapFacts (f : Frame) (h b z : Nat) : Prop :=
  f.lowIn ≤ 1 ∧ f.highIn ≤ 1 ∧ h ≤ 18 ∧ b ≤ 1 ∧ z ≤ 8 ∧
  z + f.highIn < 10 ∧ f.move ≤ 1 ∧
  (if highExit h b = 0 then f.prefix0 else f.prefix1) = true ∧
  f.suffix0 = true ∧ f.lowHead0 = [f.lowHead0.headD 0] ∧
  (
    (highPad f h b = [] ∧ f.highRight0 = [f.highRight0.headD 0]) ∨
    (highPad f h b = [(highPad f h b).headD 0] ∧ f.highRight0 = [])) ∧
  f.targetLeft = (if f.move = 0 then [] else [firstValue f h b]) ∧
  f.targetRight = (if f.move = 0 then [lastValue f z] else [])

instance (f : Frame) (h b z : Nat) : Decidable (CapFacts f h b z) := by
  unfold CapFacts
  infer_instance

/-- Only the explicit endpoint formulas are checked against the existing76
frames. No seam search, scalar-charge calculation, or cyclic claim occurs. -/
theorem cap_facts : ∀ t : Fin 76,
    CapFacts (frame t.val) (headCap t.val).1 (headCap t.val).2 (tailCap (frame t.val)) := by
  decide +kernel

#print axioms cap_facts
end N228GuardedCaps
