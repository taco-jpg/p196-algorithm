import P196.Boundaries.V3Junctions.NeutralChannel.Transport

/-! A sufficient LEFT-cap recharge component for a genuine neutral channel.
The final branch bit remains an actual normalization carry.  Full left/right
port compatibility and a returning cap are not supplied by these identities. -/
namespace V3NeutralChannel.Recharge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def leftPrefix (t : Nat) (P : List Nat) (w : Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
      [(w + (norm 10 P (mwcU 10 (B t) (U t))).2) % 10])
    ((norm 10 (U t).reverse (norm 10 P.reverse (w / 10)).2).1.headD 0 ::
      (norm 10 P.reverse (w / 10)).1.reverse)

private theorem lowCarry_le (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : lowCarry t P ≤ 1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

theorem source_low_exit (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    lowCarry t (P ++ [w,y,14]) = 1 := by
  have hc := lowCarry_le t P hP
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    rcases (by omega : lowCarry t P = 0 ∨ lowCarry t P = 1) with hc | hc
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
      simp [lowCarry, norm_append, norm_cons, norm_nil, hc]

theorem even_recharge_shape (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    leftEven t (P ++ [w,y,14]) 1 0 = leftPrefix t P w ++ [5,7,4] := by
  have hc := lowCarry_le t P hP
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [(w + (norm 10 P (mwcU 10 (B t) (U t))).2) % 10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse (w / 10)).2).1.headD 0 ::
        (norm 10 P.reverse (w / 10)).1.reverse).length := by
    simp [norm_length, Nat.add_comm]
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁' := [(y + (w + lowCarry t P) / 10) % 10,
      (14 + (y + (w + lowCarry t P) / 10) / 10) % 10, 0])
    (l₂' := [(w + (y + 1) / 10) % 10, (y + 1) % 10, 4]) hlen
  rcases hw with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    rcases (by omega : lowCarry t P = 0 ∨ lowCarry t P = 1) with hc | hc
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
      simpa [leftEven, leftPrefix, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, List.append_assoc, hc] using hz

private theorem norm_head_le (P : List Nat) (c : Nat) :
    (norm 10 P c).1.headD 0 ≤ 9 := by
  cases h : (norm 10 P c).1 with
  | nil => simp [h]
  | cons x A =>
    have hx := norm_digit_lt 10 (by decide) P c x (by simp [h])
    simpa [h] using (show x ≤ 9 by omega)

theorem leftPrefix_bounded (t : Nat) (P : List Nat) (w : Nat) :
    ∀ v ∈ leftPrefix t P w, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
      omega
    · have h := Nat.mod_lt (w + (norm 10 P (mwcU 10 (B t) (U t))).2) (by decide : 0 < 10)
      omega
  · intro v hv
    simp only [List.mem_cons, List.mem_reverse] at hv
    rcases hv with rfl | hv
    · exact norm_head_le _ _
    · have h := norm_digit_lt 10 (by decide) P.reverse (w / 10) v hv
      omega

theorem odd_recharge_shape (t : Nat) (M : List Nat) (hM : ∀ v ∈ M, v ≤ 18) :
    lowCarry t (M ++ [5,7,4]) = 0 ∧
      leftOdd t (M ++ [5,7,4]) 1 =
        leftOdd t M 0 ++ [10 + lowCarry t M,14,9] := by
  have hc := lowCarry_le t M hM
  have hz := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 M (mwcU 10 (B t) (U t))).1)
    (l₂ := (norm 10 M.reverse 0).1.reverse)
    (l₁' := [5 + lowCarry t M,7,4]) (l₂' := [5,7,5])
    (by simp [norm_length])
  rcases (by omega : lowCarry t M = 0 ∨ lowCarry t M = 1) with hc | hc
  all_goals
    change (norm 10 M (mwcU 10 (B t) (U t))).2 = _ at hc
    constructor
    · simp [lowCarry, norm_append, norm_cons, norm_nil, hc]
    · simpa [leftOdd, lowCarry, norm_append, norm_cons, norm_nil,
        List.reverse_append, List.reverse_cons, hc] using hz

/-- One neutral cell is consumed by the full even LEFT cap and recreated by
the full odd LEFT cap.  The possible new penultimate10/11 is determined by the
actual low carry of the remaining prefix, not selected independently. -/
theorem paired_left_recharge (t : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    lowCarry t (P ++ [w,y,14]) = 1 ∧
      lowCarry (t + 1) (leftEven t (P ++ [w,y,14]) 1 0) = 0 ∧
      leftOdd (t + 1) (leftEven t (P ++ [w,y,14]) 1 0) 1 =
        leftOdd (t + 1) (leftPrefix t P w) 0 ++
          [10 + lowCarry (t + 1) (leftPrefix t P w),14,9] := by
  refine ⟨source_low_exit t P w y hP hw hy, ?_⟩
  rw [even_recharge_shape t P w y hP hw hy]
  exact odd_recharge_shape (t + 1) (leftPrefix t P w) (leftPrefix_bounded t P w)

theorem recharge_counter_identity (t : Nat) (P : List Nat) (w y q : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    leftOdd (t + 1) (leftEven t (P ++ [w,y,14]) 1 0) 1 ++ List.replicate q 9 =
      (leftOdd (t + 1) (leftPrefix t P w) 0 ++
        [10 + lowCarry (t + 1) (leftPrefix t P w),14]) ++ List.replicate (q + 1) 9 := by
  rw [(paired_left_recharge t P w y hP hw hy).2.2]
  simp [List.replicate_succ, List.append_assoc]

#print axioms source_low_exit
#print axioms even_recharge_shape
#print axioms leftPrefix_bounded
#print axioms odd_recharge_shape
#print axioms paired_left_recharge
#print axioms recharge_counter_identity
end V3NeutralChannel.Recharge
