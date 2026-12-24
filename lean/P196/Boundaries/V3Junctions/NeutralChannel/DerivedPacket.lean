import P196.Boundaries.V3Junctions.NeutralChannel.RightCap

/-! The single cap [15,6,4,11,4,5] follows the independently derived
high-predecessor branch. These are right-cap obligations only: no left cap
has been supplied, and no complete ordinary trajectory is claimed. -/
namespace V3NeutralChannel
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def packet : Nat → List Nat
  | 0 => [15,6,4,11,4,5]
  | n + 1 => capNext (1 + n) (packet n)

theorem packet_initial_carries :
    highCarry 1 (packet 0) = 1 ∧ capIn 1 (packet 0) = 0 := by
  decide +kernel

theorem packet_ten_rows_bounded :
    ∀ i : Fin 10, ∀ x ∈ packet i.val, x ≤ 18 := by
  have h : ∀ i : Fin 10, (packet i.val).all (fun x => decide (x ≤ 18)) = true := by
    decide +kernel
  intro i x hx
  exact of_decide_eq_true (List.all_eq_true.mp (h i) x hx)

theorem packet_first_nine_ports :
    ∀ i : Fin 9, capPort (1 + i.val) (packet i.val) = V (2 + i.val) := by
  decide +kernel

theorem packet_after_six : packet 6 = [12,7,13,13,6,5] := by
  decide +kernel

theorem packet_phase10 : packet 9 = [9,4,10,10,3,11] := by
  decide +kernel

theorem packet_phase10_no_splice (A K : List Nat) (q : Nat)
    (hJ : ∀ x ∈ word A q (packet 9), x ≤ 18) :
    mwNextJ 10 (B 10) (U 10) (word A q (packet 9)) (V 10) (C 10) ≠
      U 11 ++ (K ++ V 11) := by
  have hw : word A q (packet 9) = word A q [9,4,10,10,3] ++ [11] := by
    rw [packet_phase10]
    simp only [word, List.append_assoc, List.cons_append, List.nil_append]
  intro h
  rw [hw] at h
  have hb : ∀ x ∈ word A q [9,4,10,10,3] ++ [11], x ≤ 18 := by
    simpa only [← hw] using hJ
  have hc := tail_constraint 10 (word A q [9,4,10,10,3]) K 11 hb h
  simp [tailAllowed] at hc

#print axioms packet_initial_carries
#print axioms packet_ten_rows_bounded
#print axioms packet_first_nine_ports
#print axioms packet_after_six
#print axioms packet_phase10
#print axioms packet_phase10_no_splice

end V3NeutralChannel
