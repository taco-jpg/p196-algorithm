import P196.Boundaries.V3Junctions.MovingRecharge.PostLeft

/-! One complete ordinary-format splice after the actual phase10 moving
repair. The next opposition is checked on the computed LEFT and RIGHT caps.
This is a finite continuation; no return or invariant class is claimed. -/
namespace V3MovingCarryFailure.AfterRepair
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def at12 : List Nat := leftOdd 11 (PostLeft.left 7) (highCarry 11 repaired)
def right12 : List Nat := capNext 11 repaired

theorem actual_left_port :
    leftPort 11 (norm 10 (PostLeft.left 7).reverse (highCarry 11 repaired)).2 = U 12 := by
  decide +kernel

theorem left_row : at12 = U 12 ++ [6,16,3,4,13,13,9] := by decide +kernel

theorem next_actual_opposition : lowCarry 12 at12 = 1 ∧
    lowCarry 12 at12 + highCarry 12 right12 = 1 := by decide +kernel

/-- The whole phase11 original splice, with the exact computed phase12 caps. -/
theorem complete_splice (q : Nat) :
    mwNextJ 10 (B 11) (U 11) (word (PostLeft.left 7) q repaired) (V 11) (C 11) =
      U 12 ++ (word at12 q right12 ++ V 12) := by
  have hR : ∀ v ∈ repaired, v ≤ 18 := by decide +kernel
  have hj : ∀ v ∈ word (PostLeft.left 7) q repaired, v ≤ 18 := by
    intro v hv
    simp only [word,List.mem_append] at hv
    rcases hv with hv | hv | hv
    · exact PostLeft.left_bounds ⟨7,by decide⟩ v hv
    · have h9 := (List.mem_replicate.mp hv).2
      omega
    · exact hR v hv
  have h := cap_odd_transport 11 (PostLeft.left 7) repaired q (by decide) hj
    PostLeft.repair_carries.2
  have hp : capPort 11 repaired = V 12 := by decide +kernel
  rw [actual_left_port,hp] at h
  simpa only [at12,right12,word,List.append_assoc] using h

#print axioms actual_left_port
#print axioms left_row
#print axioms next_actual_opposition
#print axioms complete_splice
end V3MovingCarryFailure.AfterRepair
