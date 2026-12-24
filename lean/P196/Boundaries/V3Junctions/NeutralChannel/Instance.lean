import P196.Boundaries.V3Junctions.NeutralChannel.FullPair

/-! A single background-derived nonvacuity instance of the full gluing
interface, uniform in the neutral-run length. No cap return is asserted. -/
namespace V3NeutralChannel.Control
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem background_ports :
    highCarry 0 [1,13] = 0 ∧
    capNext 0 [1,13] = [11,5] ∧
    capPort 0 [1,13] = V 1 ∧
    highCarry 1 [11,5] = 1 ∧
    capPort 1 [11,5] = V 2 ∧
    leftPort 1 (norm 10 (middleLeft 0 (U 0) 3 2).reverse 1).2 = U 2 := by
  decide +kernel

/-- The five actual cap conditions are simultaneously realized. -/
theorem background_pair (q : Nat) :
    mwNextJ 10 (B 0) (U 0)
        (word (sourceLeft (U 0) 3 2) (q + 1) [1,13]) (V 0) (C 0) =
      U 1 ++ (word (middleLeft 0 (U 0) 3 2) q (capNext 0 [1,13]) ++ V 1) ∧
    mwNextJ 10 (B 1) (U 1)
        (word (middleLeft 0 (U 0) 3 2) q (capNext 0 [1,13])) (V 1) (C 1) =
      U 2 ++ (word (returnedLeft 0 (U 0) 3) (q + 1)
        (capNext 1 (capNext 0 [1,13])) ++ V 2) := by
  have hf : (U 0).all (fun v => decide (v ≤ 18)) = true := by decide +kernel
  have hP : ∀ v ∈ U 0, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hf v hv)
  obtain ⟨hd0, hnext, hr0, hd1, hr1, hl1⟩ := background_ports
  have h := glued_pair 0 q 3 2 13 (U 0) [1] (by decide) hP (by decide) (by decide)
    (by intro v hv; simp at hv; omega) hd0 hr0
    (by simpa only [List.cons_append, List.nil_append, hnext] using hd1)
    (by simpa only [List.cons_append, List.nil_append, hnext] using hr1) hl1
  simpa only [Nat.zero_add, Nat.reduceAdd, List.cons_append, List.nil_append] using h

#print axioms background_ports
#print axioms background_pair
end V3NeutralChannel.Control
