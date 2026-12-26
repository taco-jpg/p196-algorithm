import P196.Boundaries.V3Junctions.MovingCarryFailure.AfterRepair
import P196.Boundaries.V3Junctions.MovingCarryFailure.Trace

/-! The actual LEFT continuation of the retained phase10 moving repair.
Only the transitions at phases11,12,13 are asserted as complete splices.
The phase14 caps have equal zero inlets, so the opposed-inlet neutral-channel
transport cannot be continued there. This is a scoped failure of this joined
continuation, not a nonexistence theorem for other cap shapes or moving trims.
-/
namespace V3MovingCarryFailure.Left
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def cap : Nat → List Nat
  | 0 => PostLeft.left 7
  | n + 1 =>
    if (11 + n) % 2 = 0 then
      leftEven (11 + n) (cap n) (capIn (11 + n) (Trace.row n))
        (highCarry (11 + n) (Trace.row n))
    else leftOdd (11 + n) (cap n) (highCarry (11 + n) (Trace.row n))

theorem cap_bounds : ∀ n : Fin 4, ∀ v ∈ cap n.val, v ≤ 18 := by decide +kernel

theorem actual_opposition : ∀ n : Fin 3,
    lowCarry (11 + n.val) (cap n.val) +
      highCarry (11 + n.val) (Trace.row n.val) = 1 := by decide +kernel

theorem actual_odd_left_ports : ∀ n : Fin 3, (11 + n.val) % 2 = 1 →
    leftPort (11 + n.val)
      (norm 10 (cap n.val).reverse
        (highCarry (11 + n.val) (Trace.row n.val))).2 =
      U (11 + n.val + 1) := by decide +kernel

private theorem right_data : ∀ n : Fin 3,
    capNext (11 + n.val) (Trace.row n.val) = Trace.row (n.val + 1) ∧
    capPort (11 + n.val) (Trace.row n.val) = V (11 + n.val + 1) ∧
    (Trace.row n.val).dropLast ++ [(Trace.row n.val).getLast!] =
      Trace.row n.val := by decide +kernel

/-- The three whole original splices after the moving repair. The existing
phase11 splice is reused, and both remaining steps retain the actual caps. -/
theorem complete_steps (n : Fin 3) (q : Nat) :
    mwNextJ 10 (B (11 + n.val)) (U (11 + n.val))
      (word (cap n.val) (q + growth (11 + n.val)) (Trace.row n.val))
      (V (11 + n.val)) (C (11 + n.val)) =
    U (11 + n.val + 1) ++
      (word (cap (n.val + 1)) q (Trace.row (n.val + 1)) ++
        V (11 + n.val + 1)) := by
  by_cases hz : n.val = 0
  · have hc : cap (n.val + 1) = AfterRepair.at12 := by
      simp only [hz, Nat.zero_add, cap, Nat.reduceAdd, Nat.reduceMod,
        Nat.one_ne_zero, ↓reduceIte, Trace.row, AfterRepair.at12]
    have hr : Trace.row (n.val + 1) = AfterRepair.right12 := by
      rw [← (right_data n).1, hz]
      rfl
    simpa only [hc, hr, hz, Nat.add_zero, cap, Trace.row,
      show growth 11 = 0 by decide, Nat.reduceAdd] using AfterRepair.complete_splice q
  have hL := cap_bounds ⟨n.val,by omega⟩
  have hR := (Trace.trace_bounds ⟨n.val,by omega⟩).2
  have hop := actual_opposition n
  have hnext := (right_data n).1
  have hport := (right_data n).2.1
  by_cases ht : (11 + n.val) % 2 = 0
  · have hg : growth (11 + n.val) = 1 := by simp [growth,ht]
    rw [hg]
    have hs := (right_data n).2.2
    have hj := word_bound (cap n.val) (Trace.row n.val) (q + 1) hL hR
    have hj' : ∀ v ∈ word (cap n.val) (q + 1)
        ((Trace.row n.val).dropLast ++ [(Trace.row n.val).getLast!]),
        v ≤ 18 := by simpa only [hs] using hj
    have hop' : lowCarry (11 + n.val) (cap n.val) +
        highCarry (11 + n.val)
          ((Trace.row n.val).dropLast ++ [(Trace.row n.val).getLast!]) = 1 := by
      simpa only [hs] using hop
    have h := cap_even_transport (11 + n.val) (cap n.val)
      (Trace.row n.val).dropLast q (Trace.row n.val).getLast! ht hj' hop'
    rw [hs, hport, hnext] at h
    simpa only [cap,ht,if_pos rfl,word,List.append_assoc] using h
  · have ht1 : (11 + n.val) % 2 = 1 := by omega
    have hg : growth (11 + n.val) = 0 := by simp [growth,ht1]
    rw [hg,Nat.add_zero]
    have hj := word_bound (cap n.val) (Trace.row n.val) q hL hR
    have h := cap_odd_transport (11 + n.val) (cap n.val)
      (Trace.row n.val) q ht1 hj hop
    rw [actual_odd_left_ports n ht1,hport,hnext] at h
    simpa only [cap,ht,if_false,word,List.append_assoc] using h

/-- At the first subsequent phase the actual two inlets are both zero.
No claim about the trajectory after this failed neutral opposition is made. -/
theorem phase14_equal_inlets : lowCarry 14 (cap 3) = 0 ∧
    highCarry 14 (Trace.row 3) = 0 ∧
    lowCarry 14 (cap 3) + highCarry 14 (Trace.row 3) ≠ 1 := by decide +kernel

/-- Both normalizations therefore retain literal nines in the protected
wire. In particular this is not the opposing 0/9 digit pair used by the
neutral-channel transport theorems. -/
theorem phase14_normalizations (q : Nat) :
    norm 10 (word (cap 3) q (Trace.row 3)) (mwcU 10 (B 14) (U 14)) =
      ((norm 10 (cap 3) (mwcU 10 (B 14) (U 14))).1 ++
        (List.replicate q 9 ++ (norm 10 (Trace.row 3) 0).1),
       (norm 10 (Trace.row 3) 0).2) ∧
    norm 10 (word (cap 3) q (Trace.row 3)).reverse (rightCarry 14) =
      ((norm 10 (Trace.row 3).reverse (rightCarry 14)).1 ++
        (List.replicate q 9 ++ (norm 10 (cap 3).reverse 0).1),
       (norm 10 (cap 3).reverse 0).2) := by
  constructor
  · simpa only [Nat.sub_zero, Nat.mul_one] using
      low_normalization 14 (cap 3) (Trace.row 3) q 0 (by decide)
        phase14_equal_inlets.1
  · simpa only [Nat.sub_zero, Nat.mul_one] using
      high_normalization 14 (cap 3) (Trace.row 3) q 0 (by decide)
        phase14_equal_inlets.2.1

#print axioms cap_bounds
#print axioms actual_opposition
#print axioms actual_odd_left_ports
#print axioms complete_steps
#print axioms phase14_equal_inlets
#print axioms phase14_normalizations
end V3MovingCarryFailure.Left
