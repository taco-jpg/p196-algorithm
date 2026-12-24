import P196.Boundaries.V3Junctions.JunctionClosure.Phases
import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Periodic.Rec0.SharpShield.TraceData

/-! Specific protected central words for the retained decimal72-step target.
These definitions supply no returning junction or accepted cycle. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure P8SharpShield

def coreStep (g : Nat) (Q : List Nat) : List Nat :=
  pairs (if g = 0 then (norm 10 Q 0).1.tail.dropLast
    else (norm 10 Q 0).1.tail)

def innerCount (t : Nat) : Nat := 2 + (2 + (t + 1) / 2) / 6

def innerCore (t : Nat) : List Nat :=
  rp (V t) (innerCount t) ++ (C t ++ rp (V t).reverse (innerCount t))

def innerBuffer (t : Nat) : List Nat :=
  ((rp (V t) 31).drop (t % 3)).take (90 - t)

def coreRow (t : Nat) : List Nat := frame (innerBuffer t) (innerCore t)

def outerRow (t : Nat) : List Nat :=
  P8SharpShield.row ⟨t % 161, Nat.mod_lt _ (by decide)⟩

def outerPrefix (t : Nat) : List Nat := B t ++ rp (U t) 2

def rowFacts (t : Nat) : Prop :=
  2 ≤ (coreRow t).length ∧
  (coreRow t).length = 194 - 2 * t + (t + 1) / 2 ∧
  (innerBuffer t).length = 90 - t ∧
  (coreRow t).head? ≠ some 9 ∧
  (norm 10 (coreRow t) 0).1.tail = (norm 10 (coreRow t) 1).1.tail ∧
  (coreRow t).all (fun v => decide (v ≤ 18)) = true

instance (t : Nat) : Decidable (rowFacts t) := by
  unfold rowFacts
  infer_instance

def outerFacts (t : Nat) : Prop :=
  (outerPrefix t).length = 79 ∧
  (outerPrefix t).IsPrefix (outerRow t) ∧
  ∀ c : Fin 2, P8SharpShield.gamma (outerRow t) c.val = growth t

instance (t : Nat) : Decidable (outerFacts t) := by
  unfold outerFacts
  infer_instance

end V3FiniteReturnBridge
