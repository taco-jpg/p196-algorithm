import P196.Boundaries.V3Junctions.ComplementBuffer.Even

/-! The remaining outside-prefix condition for a complete complementary-buffer
even/odd pair. This is an exact condition on the computed finite prefix, not a
claim that the condition is preserved or that a returning cap exists. -/
namespace V3ComplementBuffer.Boundary
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def middle (t : Nat) (P : List Nat) : List Nat :=
  V3NeutralChannel.Recharge.leftPrefix t P ((buffer t).headD 0)

def advance (t : Nat) (P : List Nat) : List Nat := leftOdd (t+1) (middle t P) 1

theorem advance_length (t : Nat) (P : List Nat) :
    (advance t P).length=P.length+1 := by
  simp [advance,middle,leftOdd,V3NeutralChannel.Recharge.leftPrefix,norm_length,
    Nat.add_comm]

/-- Both complete RIGHT ports are actual finite-word equations. With those
ports, the full buffer is restored after the pair exactly when the computed
middle outside prefix has low exit one. -/
theorem paired_buffer_exact_iff (t x : Nat) (P S : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1))
    (hportNext : capPort (t+1) (capNext t (S++[x]))=V (t+2)) :
    oddPrefix (t+1) (evenPrefix t (P++buffer t) S x) (capNext t (S++[x])) =
      advance t P ++ buffer (t+2) ↔ lowCarry (t+1) (middle t P)=1 := by
  have ho : ¬t%2=1 := by omega
  have ht1 : (t+1)%2=1 := by omega
  have hnext : ∀ v ∈ capNext t (S++[x]), v≤18 := by
    simp only [capNext,ho,if_false,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse]
    apply Agent2Exterior.zip_digit_bound
    · intro v hv
      have h := norm_digit_lt 10 (by decide) (S++[x]) (capIn t (S++[x])) v hv
      omega
    · intro v hv
      simp only [List.mem_cons,List.mem_reverse] at hv
      rcases hv with rfl | hv
      · omega
      · have h := norm_digit_lt 10 (by decide) S.reverse ((x+rightCarry t)/10) v hv
        omega
  have hmid := V3NeutralChannel.Recharge.leftPrefix_bounded t P ((buffer t).headD 0)
  rw [even_buffer_transport t x P S ht hP hR hport]
  have h := odd_buffer_exact_iff (t+1) (middle t P) (capNext t (S++[x]))
    ht1 hmid hnext (by simpa only [Nat.add_assoc] using hportNext)
  simpa only [middle,advance,Nat.add_assoc] using h

#print axioms advance_length
#print axioms paired_buffer_exact_iff
end V3ComplementBuffer.Boundary
