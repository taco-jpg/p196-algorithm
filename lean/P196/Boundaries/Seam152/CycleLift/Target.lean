import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! Private exact target for a possible two-lap N76 seam return.
No accepted seam, construction, numerical query or existence theorem is asserted.
The seam index is modulo152; all background pieces and trims retain absolute time. -/
namespace N152Audit

open Agent120.Neutral MovingWall N76AssemblyMod11

def edge152 (Q : Nat → List Nat) (t : Nat) : MWEdge :=
  makeEdge (pieces t) (pieces (t + 1))
    (Q (t % 152)) (Q ((t + 1) % 152)) (trims t)

def Width18 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 152 → (Q t).length = 18

/-- The proposed search obligation; it does not assert a one-lap return. -/
def First152 (Q : Nat → List Nat) : Prop :=
  Width18 Q ∧ ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true

/-- Mandatory actual finite assembly checks before using original MovingWall
cycle soundness. These456 absolute-time edges are not silently identified with
N76AssemblyMod11.edge, whose seam index is modulo76. -/
def Target (Q : Nat → List Nat) : Prop :=
  Width18 Q ∧ ∀ t, t < 456 → mwedgeOK 10 (edge152 Q t) = true

/-- Optional distinction only; not an additional search restriction here. -/
def StrictSecondLap (Q : Nat → List Nat) : Prop := Q 76 ≠ Q 0

theorem displacement_rate (t : Nat) : t * 20 / 152 = displacement t := by
  unfold displacement
  omega

theorem first_lap_target (Q : Nat → List Nat) :
    (edge152 Q 75).J2 = junction (pieces 76) (Q 76) := by rfl

theorem second_lap_source (Q : Nat → List Nat) :
    (edge152 Q 76).J = junction (pieces 76) (Q 76) := by rfl

theorem two_lap_target (Q : Nat → List Nat) :
    (edge152 Q 151).J2 = junction (pieces 152) (Q 0) := by rfl

theorem full_assembly_target (Q : Nat → List Nat) :
    (edge152 Q 455).J2 = junction (pieces 456) (Q 0) := by rfl

theorem old_first_lap_target (Q : Nat → List Nat) :
    (N76AssemblyMod11.edge Q 75).J2 = junction (pieces 76) (Q 0) := by rfl

theorem two_lap_outer_trim : (trims 151).pJL = 2 := by decide

#print axioms displacement_rate
#print axioms first_lap_target
#print axioms second_lap_source
#print axioms two_lap_target
#print axioms full_assembly_target
#print axioms old_first_lap_target
#print axioms two_lap_outer_trim

end N152Audit
