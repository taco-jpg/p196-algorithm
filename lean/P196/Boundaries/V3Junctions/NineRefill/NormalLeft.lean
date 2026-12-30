import P196.Boundaries.V3Junctions.NeutralChannel.Recharge

/-! Actual LEFT carry gate after two normal recharge pairs. All remaining
prefix carries are retained; realization of the RIGHT inlets is separate. -/
namespace V3NineRefill.NormalLeft
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem carry_le (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : lowCarry t P ≤ 1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t : Nat) (P : List Nat) (d : Nat) :
    ∀ v ∈ leftOdd t P d, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

def returned (t : Nat) (P : List Nat) (w : Nat) : List Nat :=
  leftOdd (t + 1) (leftPrefix t P w) 0 ++
    [10 + lowCarry (t + 1) (leftPrefix t P w),14]

theorem first_return_carry (t : Nat) (P : List Nat) (w : Nat) :
    lowCarry (t + 2) (returned t P w) = 1 := by
  have hk := carry_le (t + 1) (leftPrefix t P w) (leftPrefix_bounded t P w)
  have hc := carry_le (t + 2) (leftOdd (t + 1) (leftPrefix t P w) 0) (odd_bound _ _ _)
  simp only [returned,lowCarry,norm_append,norm_cons,norm_nil]
  change (14 + (10 + lowCarry (t + 1) (leftPrefix t P w) +
      lowCarry (t + 2) (leftOdd (t + 1) (leftPrefix t P w) 0)) / 10) / 10 = 1
  omega

theorem even_high_tail (s k : Nat) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) (hk : k ≤ 1) :
    leftEven s (Q ++ [10+k,14]) 1 0 = leftPrefix s Q (10+k) ++ [6+k,4] := by
  have hc := carry_le s Q hQ
  have hlen :
      ((norm 10 Q (mwcU 10 (B s) (U s))).1 ++
        [(10+k+(norm 10 Q (mwcU 10 (B s) (U s))).2)%10]).length =
      ((norm 10 (U s).reverse (norm 10 Q.reverse ((10+k)/10)).2).1.headD 0 ::
        (norm 10 Q.reverse ((10+k)/10)).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,0]) (l₂' := [1+k,4]) hlen
  rcases (by omega : k=0 ∨ k=1) with rfl | rfl
  all_goals
    rcases (by omega : lowCarry s Q=0 ∨ lowCarry s Q=1) with hc | hc
    all_goals
      change (norm 10 Q (mwcU 10 (B s) (U s))).2 = _ at hc
      simpa [leftEven,leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
        List.reverse_append,List.reverse_cons,List.append_assoc,hc] using hz

theorem odd_high_tail (s k : Nat) (H : List Nat)
    (hH : ∀ v ∈ H, v ≤ 18) (hk : k ≤ 1) :
    lowCarry s (H ++ [6+k,4]) = 0 ∧
      leftOdd s (H ++ [6+k,4]) 1 =
        leftOdd s H 0 ++ [12+2*k+lowCarry s H,9] := by
  have hc := carry_le s H hH
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 H (mwcU 10 (B s) (U s))).1)
    (l₂ := (norm 10 H.reverse 0).1.reverse)
    (l₁' := [6+k+lowCarry s H,4]) (l₂' := [6+k,5]) (by simp [norm_length])
  rcases (by omega : k=0 ∨ k=1) with rfl | rfl
  all_goals
    rcases (by omega : lowCarry s H=0 ∨ lowCarry s H=1) with hc | hc
    all_goals
      change (norm 10 H (mwcU 10 (B s) (U s))).2 = _ at hc
      constructor
      · simp [lowCarry,norm_append,norm_cons,norm_nil,hc]
      · simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
          List.reverse_append,List.reverse_cons,hc] using hz

private theorem tail_exit_one (s k : Nat) (H : List Nat)
    (hH : ∀ v ∈ H, v ≤ 18) (hk : k ≤ 1) :
    lowCarry (s+1) (leftOdd s H 0 ++ [12+2*k+lowCarry s H,9]) = 1 := by
  have hc := carry_le s H hH
  have hd := carry_le (s+1) (leftOdd s H 0) (odd_bound _ _ _)
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (9 + (12+2*k+lowCarry s H+lowCarry (s+1) (leftOdd s H 0))/10)/10=1
  omega

/-- For the next RIGHT high inlets0 then1, the LEFT low exits are1,0,1.
The prefix used in this statement is already normalized and hence bounded. -/
theorem second_pair_carries (t : Nat) (P : List Nat) (w : Nat) :
    lowCarry (t+2) (returned t P w)=1 ∧
    lowCarry (t+3) (leftEven (t+2) (returned t P w) 1 0)=0 ∧
    lowCarry (t+4)
      (leftOdd (t+3) (leftEven (t+2) (returned t P w) 1 0) 1)=1 := by
  let k := lowCarry (t+1) (leftPrefix t P w)
  let Q := leftOdd (t+1) (leftPrefix t P w) 0
  let H := leftPrefix (t+2) Q (10+k)
  have hk : k≤1 := carry_le (t+1) (leftPrefix t P w) (leftPrefix_bounded t P w)
  have he : leftEven (t+2) (returned t P w) 1 0 = H ++ [6+k,4] :=
    even_high_tail (t+2) k Q (odd_bound _ _ _) hk
  have hh : ∀ v ∈ H, v≤18 := leftPrefix_bounded _ _ _
  have ho := odd_high_tail (t+3) k H hh hk
  refine ⟨first_return_carry t P w,?_,?_⟩
  · rw [he]
    exact ho.1
  · rw [he,ho.2]
    simpa only [show t+4=(t+3)+1 by omega] using tail_exit_one (t+3) k H hh hk

#print axioms first_return_carry
#print axioms even_high_tail
#print axioms odd_high_tail
#print axioms second_pair_carries
end V3NineRefill.NormalLeft
