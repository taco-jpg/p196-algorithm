import P196.Boundaries.V3Junctions.MovingRecharge.Coupled
import P196.Boundaries.V3Junctions.MovingRecharge.PostConversion

/-! Actual LEFT continuation at the concrete returned mirror/R2 state.
The RIGHT exits are the computed post-conversion caps, not free bits.
The zero-inner-trim repair and the neutral-cell transfers stay explicit.
This finite continuation supplies no invariant class or returning cap. -/
namespace V3MovingRecharge.PostLeft
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def left : Nat → List Nat
  | 0 => Coupled.L2
  | n + 1 =>
    if (4 + n) % 2 = 0 then
      leftEven (4 + n) (left n) (capIn (4 + n) (post n))
        (highCarry (4 + n) (post n))
    else leftOdd (4 + n) (left n) (highCarry (4 + n) (post n))

theorem left_bounds : ∀ n : Fin 8, ∀ v ∈ left n.val, v ≤ 18 := by decide +kernel

theorem actual_opposition : ∀ n : Fin 7,
    lowCarry (4 + n.val) (left n.val) + highCarry (4 + n.val) (post n.val) = 1 := by
  decide +kernel

theorem actual_odd_left_ports : ∀ n : Fin 6, (4 + n.val) % 2 = 1 →
    leftPort (4 + n.val)
      (norm 10 (left n.val).reverse (highCarry (4 + n.val) (post n.val))).2 =
      U (4 + n.val + 1) := by decide +kernel

private theorem right_decomposition : ∀ n : Fin 7,
    (post n.val).dropLast ++ [(post n.val).getLast!] = post n.val := by decide +kernel

/-- Six complete original fixed-inner-trim splices, uniform in the neutral
length. Each even source needs one additional neutral coefficient. -/
theorem complete_steps (n : Fin 6) (q : Nat) :
    mwNextJ 10 (B (4 + n.val)) (U (4 + n.val))
      (word (left n.val) (q + growth (4 + n.val)) (post n.val))
      (V (4 + n.val)) (C (4 + n.val)) =
    U (4 + n.val + 1) ++
      (word (left (n.val + 1)) q (post (n.val + 1)) ++ V (4 + n.val + 1)) := by
  have hn7 : n.val < 7 := by omega
  have hL := left_bounds ⟨n.val,by omega⟩
  have hR := post_bounds ⟨n.val,hn7⟩
  have hop := actual_opposition ⟨n.val,hn7⟩
  have hport : capPort (4 + n.val) (post n.val) = V (4 + n.val + 1) := by
    simpa only [show 5 + n.val = 4 + n.val + 1 by omega] using post_ports n
  by_cases ht : (4 + n.val) % 2 = 0
  · have hg : growth (4 + n.val) = 1 := by simp [growth,ht]
    rw [hg]
    have hs := right_decomposition ⟨n.val,hn7⟩
    have hj := word_bound (left n.val) (post n.val) (q + 1) hL hR
    have hj' : ∀ v ∈ word (left n.val) (q + 1)
        ((post n.val).dropLast ++ [(post n.val).getLast!]), v ≤ 18 := by
      simpa only [hs] using hj
    have hop' : lowCarry (4 + n.val) (left n.val) +
        highCarry (4 + n.val) ((post n.val).dropLast ++ [(post n.val).getLast!]) = 1 := by
      simpa only [hs] using hop
    have h := cap_even_transport (4 + n.val) (left n.val) (post n.val).dropLast q
      (post n.val).getLast! ht hj' hop'
    rw [hs, hport] at h
    simpa only [left,ht,if_pos rfl,post,word,List.append_assoc] using h
  · have ht1 : (4 + n.val) % 2 = 1 := by omega
    have hg : growth (4 + n.val) = 0 := by simp [growth,ht1]
    rw [hg,Nat.add_zero]
    have hj := word_bound (left n.val) (post n.val) q hL hR
    have h := cap_odd_transport (4 + n.val) (left n.val) (post n.val) q ht1 hj hop
    rw [actual_odd_left_ports n ht1,hport] at h
    simpa only [left,ht,if_false,post,word,List.append_assoc] using h

/-- The next LEFT input required by the already-proved moving repair is
actual, and its output remains opposite to the repaired RIGHT cap. -/
theorem repair_carries : lowCarry 10 (left 6) = 0 ∧
    lowCarry 11 (left 7) + highCarry 11 repaired = 1 := by decide +kernel

theorem complete_moving_repair (q : Nat) :
    mwNextJ 10 (B 10) (U 10) (word (left 6) (q + 1) (post 6)) (V 10) (C 10) =
      U 11 ++ word (left 7) q repaired := by
  have hj := word_bound (left 6) (post 6) (q + 1) (left_bounds ⟨6,by decide⟩)
    (post_bounds ⟨6,by decide⟩)
  have h := post_moving_repair (left 6) q hj repair_carries.1
  have hl : left 7 = leftEven 10 (left 6) 0 1 := by
    simp only [left,Nat.reduceAdd,Nat.reduceMod,↓reduceIte,
      post_repair_data.2.1,post_repair_data.2.2.1]
  simpa only [hl] using h

#print axioms left_bounds
#print axioms actual_opposition
#print axioms actual_odd_left_ports
#print axioms complete_steps
#print axioms repair_carries
#print axioms complete_moving_repair
end V3MovingRecharge.PostLeft
