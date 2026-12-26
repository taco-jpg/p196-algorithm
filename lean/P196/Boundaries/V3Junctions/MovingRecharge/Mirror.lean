import P196.Boundaries.V3Junctions.NeutralChannel.Recharge

/-! The opposite-polarity LEFT recharge component. This is a complete cap
identity with actual carries, not a closed cap or an accepted whole splice. -/
namespace V3MovingRecharge.Mirror
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem carry_le (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : lowCarry t P ≤ 1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

theorem source_low_exit (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 6 ∨ w = 15) (hy : y = 7 ∨ y = 16) :
    lowCarry t (P ++ [w,y,4]) = 0 := by
  have hc := carry_le t P hP
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    rcases (by omega : lowCarry t P = 0 ∨ lowCarry t P = 1) with hc | hc
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
      simp [lowCarry, norm_append, norm_cons, norm_nil, hc]

theorem even_recharge_shape (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 6 ∨ w = 15) (hy : y = 7 ∨ y = 16) :
    leftEven t (P ++ [w,y,4]) 0 1 = leftPrefix t P w ++ [13,11,14] := by
  have hc := carry_le t P hP
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [(w + (norm 10 P (mwcU 10 (B t) (U t))).2) % 10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse (w / 10)).2).1.headD 0 ::
        (norm 10 P.reverse (w / 10)).1.reverse).length := by
    simp [norm_length, Nat.add_comm]
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁' := [(y + (w + lowCarry t P) / 10) % 10,
      (4 + (y + (w + lowCarry t P) / 10) / 10) % 10, 9])
    (l₂' := [(w + y / 10) % 10, y % 10, 5]) hlen
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    rcases (by omega : lowCarry t P = 0 ∨ lowCarry t P = 1) with hc | hc
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
      simpa [leftEven, leftPrefix, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, List.append_assoc, hc] using hz

theorem odd_recharge_shape (t : Nat) (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    lowCarry t (M ++ [13,11,14]) = 1 ∧
      leftOdd t (M ++ [13,11,14]) 0 =
        leftOdd t M 1 ++ [7 + lowCarry t M,4,9] := by
  have hc := carry_le t M hM
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 M (mwcU 10 (B t) (U t))).1)
    (l₂ := (norm 10 M.reverse 1).1.reverse)
    (l₁' := [3 + lowCarry t M,2,5]) (l₂' := [4,2,4])
    (by simp [norm_length])
  rcases (by omega : lowCarry t M = 0 ∨ lowCarry t M = 1) with hc | hc
  all_goals
    change (norm 10 M (mwcU 10 (B t) (U t))).2 = _ at hc
    constructor
    · simp [lowCarry, norm_append, norm_cons, norm_nil, hc]
    · simpa [leftOdd, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, hc] using hz

theorem paired_left_recharge (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 6 ∨ w = 15) (hy : y = 7 ∨ y = 16) :
    lowCarry t (P ++ [w,y,4]) = 0 ∧
      lowCarry (t + 1) (leftEven t (P ++ [w,y,4]) 0 1) = 1 ∧
      leftOdd (t + 1) (leftEven t (P ++ [w,y,4]) 0 1) 0 =
        leftOdd (t + 1) (leftPrefix t P w) 1 ++
          [7 + lowCarry (t + 1) (leftPrefix t P w),4,9] := by
  refine ⟨source_low_exit t P w y hP hw hy, ?_⟩
  rw [even_recharge_shape t P w y hP hw hy]
  exact odd_recharge_shape (t + 1) (leftPrefix t P w) (leftPrefix_bounded t P w)

theorem returned_low_exit (t : Nat) (P : List Nat) (w : Nat) :
    lowCarry (t + 2)
      (leftOdd (t + 1) (leftPrefix t P w) 1 ++
        [7 + lowCarry (t + 1) (leftPrefix t P w),4]) = 0 := by
  have hm := leftPrefix_bounded t P w
  have hk := carry_le (t + 1) (leftPrefix t P w) hm
  have hb : ∀ v ∈ leftOdd (t + 1) (leftPrefix t P w) 1, v ≤ 18 := by
    apply Agent2Exterior.zip_digit_bound
    · intro v hv
      have h := norm_digit_lt 10 (by decide) (leftPrefix t P w)
        (mwcU 10 (B (t + 1)) (U (t + 1))) v hv
      omega
    · intro v hv
      have h := norm_digit_lt 10 (by decide) (leftPrefix t P w).reverse 1 v
        (List.mem_reverse.mp hv)
      omega
  have hc := carry_le (t + 2) _ hb
  simp only [lowCarry, norm_append, norm_cons, norm_nil]
  change (4 + (7 + lowCarry (t + 1) (leftPrefix t P w) +
      lowCarry (t + 2) (leftOdd (t + 1) (leftPrefix t P w) 1)) / 10) / 10 = 0
  omega

theorem recharge_counter_identity (t : Nat) (P : List Nat) (w y q : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 6 ∨ w = 15) (hy : y = 7 ∨ y = 16) :
    leftOdd (t + 1) (leftEven t (P ++ [w,y,4]) 0 1) 0 ++ List.replicate q 9 =
      (leftOdd (t + 1) (leftPrefix t P w) 1 ++
        [7 + lowCarry (t + 1) (leftPrefix t P w),4]) ++ List.replicate (q + 1) 9 := by
  rw [(paired_left_recharge t P w y hP hw hy).2.2]
  simp [List.replicate_succ, List.append_assoc]

#print axioms source_low_exit
#print axioms even_recharge_shape
#print axioms odd_recharge_shape
#print axioms paired_left_recharge
#print axioms returned_low_exit
#print axioms recharge_counter_identity
end V3MovingRecharge.Mirror
