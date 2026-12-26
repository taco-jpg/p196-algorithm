import P196.Boundaries.V3Junctions.NeutralChannel.Transport

/-! Forward right-cap contract. The low inlet is fixed by the actual
reverse carry and the requirement that the intervening channel remains nine.
This is not an independently assignable port. -/
namespace V3NeutralChannel
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def capIn (t : Nat) (R : List Nat) : Nat := 1 - highCarry t R

def capNext (t : Nat) (R : List Nat) : List Nat :=
  if t % 2 = 1 then capOdd t R (capIn t R)
  else match R.reverse with
    | [] => []
    | x :: S => capEven t S.reverse x (capIn t R) (highCarry t R)

def capPort (t : Nat) (R : List Nat) : List Nat :=
  if t % 2 = 1 then rightPort t (norm 10 R (capIn t R)).2
  else match R.reverse with
    | [] => []
    | x :: S => evenRightPort t x (norm 10 S.reverse (capIn t R)).2

theorem actual_opposed_inlet (t : Nat) (R : List Nat)
    (hR : ∀ x ∈ R, x ≤ 18) :
    highCarry t R ≤ 1 ∧ capIn t R ≤ 1 ∧ capIn t R + highCarry t R = 1 := by
  have hd : highCarry t R ≤ 1 := by
    apply norm_carry_le_one 10 (by decide) R.reverse (rightCarry t)
    · intro x hx
      exact hR x (List.mem_reverse.mp hx)
    · exact rightCarry_le t
  exact ⟨hd, by unfold capIn; omega, by unfold capIn; omega⟩

theorem cap_odd_transport (t : Nat) (A R : List Nat) (q : Nat)
    (ht : t % 2 = 1) (hJ : ∀ x ∈ word A q R, x ≤ 18)
    (hop : lowCarry t A + highCarry t R = 1) :
    mwNextJ 10 (B t) (U t) (word A q R) (V t) (C t) =
      leftPort t (norm 10 A.reverse (highCarry t R)).2 ++
        (leftOdd t A (highCarry t R) ++ (List.replicate q 9 ++
          (capNext t R ++ capPort t R))) := by
  have hR : ∀ x ∈ R, x ≤ 18 := by
    intro x hx
    exact hJ x (by simp [word, hx])
  have hc := actual_opposed_inlet t R hR
  have heq : lowCarry t A = capIn t R := by unfold capIn; omega
  simpa only [capNext, capPort, ht, if_pos rfl] using
    odd_raw_channel t A R q (capIn t R) (highCarry t R) ht hc.2.1 hc.1
      heq rfl hc.2.2 hJ

theorem cap_even_transport (t : Nat) (A R : List Nat) (q x : Nat)
    (ht : t % 2 = 0) (hJ : ∀ y ∈ word A (q + 1) (R ++ [x]), y ≤ 18)
    (hop : lowCarry t A + highCarry t (R ++ [x]) = 1) :
    mwNextJ 10 (B t) (U t) (word A (q + 1) (R ++ [x])) (V t) (C t) =
      U (t + 1) ++ (leftEven t A (capIn t (R ++ [x])) (highCarry t (R ++ [x])) ++
        (List.replicate q 9 ++ (capNext t (R ++ [x]) ++ capPort t (R ++ [x])))) := by
  have hR : ∀ y ∈ R ++ [x], y ≤ 18 := by
    intro y hy
    exact hJ y (by simp [word, hy])
  have hc := actual_opposed_inlet t (R ++ [x]) hR
  have heq : lowCarry t A = capIn t (R ++ [x]) := by unfold capIn; omega
  have ho : ¬t % 2 = 1 := by omega
  simpa only [capNext, capPort, if_neg ho, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.reverse_reverse] using
    even_raw_channel t A R q x (capIn t (R ++ [x])) (highCarry t (R ++ [x]))
      ht hc.2.1 hc.1 heq rfl hc.2.2 hJ

#print axioms actual_opposed_inlet
#print axioms cap_odd_transport
#print axioms cap_even_transport
end V3NeutralChannel
