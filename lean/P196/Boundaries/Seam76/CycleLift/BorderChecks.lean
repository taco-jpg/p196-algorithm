import P196.Boundaries.Seam76.CycleLift.BorderData

/-! Literal finite predicates for the fixed N76 borders. -/
namespace N76CycleLift.BorderChecks
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def geometry (t : Nat) : Prop :=
  (pieces t).U.length = 20 ∧ (pieces t).V.length = 3 ∧
  (pieces t).left.all (fun v => decide (v ≤ 18)) = true ∧
  (pieces t).right.all (fun v => decide (v ≤ 18)) = true ∧
  beforeLength t ≤ (targetBefore t).length ∧ seamMove t ≤ 1 ∧
  (targetBefore t).length + (targetAfter t).length =
    beforeLength t + (pieces t).right.length + 3

instance (t : Nat) : Decidable (geometry t) := by
  unfold geometry
  infer_instance

def shift (t e : Nat) : Prop :=
  lowHead (t + 76) e = lowHead t e ∧
  highLeft (t + 76) e = highLeft t e ∧
  highRight (t + 76) e = highRight t e ∧
  (prefixMatches (t + 76) e ↔ prefixMatches t e) ∧
  (suffixMatches (t + 76) e ↔ suffixMatches t e)

instance (t e : Nat) : Decidable (shift t e) := by
  unfold shift
  infer_instance

def target (t : Nat) : Prop :=
  targetLeft (t + 76) = targetLeft t ∧
  targetRight (t + 76) = targetRight t

instance (t : Nat) : Decidable (target t) := by
  unfold target
  infer_instance

end N76CycleLift.BorderChecks
