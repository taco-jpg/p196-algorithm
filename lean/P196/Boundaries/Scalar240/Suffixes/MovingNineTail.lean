import P196.Boundaries.Scalar240.Core.JointPhysical
import P196.Boundaries.Scalar240.Suffixes.Tail

/-!
Shared-word moving-edge nine-tail obstructions for complementary carry bits.
The target normalization time is arbitrary. Both cases propagate to the
source endpoint, where existing edge_physical_data equates BOTH source
terminal carries to the SAME scalarCarry t. No scalar value is assumed.

The seven private normalization/getD helper bodies below are copied
unchanged from JointPhysical blob436c24b761df9842ae6ac4484adfcc4eb3599bd6
because their original declarations are private. Tail.rawWindow_getD and
JointChargeSupport.edge_physical_data are reused directly. These existing
helper proofs carry no new-result credit.
-/
namespace W20ScalarT240.MovingNineTail
open JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem low_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    lowCarry t Q (j + 1) = (Q.getD j 0 + lowCarry t Q j) / 10 := by
  unfold lowCarry
  rw [List.take_succ_eq_append_getElem hj, norm_append_eq, getD_at Q j hj]
  rfl

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem norm_digit_at (Q : List Nat) (c j : Nat) (hj : j < Q.length) :
    (norm Q c).1.getD j 0 =
      (Q.getD j 0 + (norm (Q.take j) c).2) % 10 := by
  induction Q generalizing c j with
  | nil => simp at hj
  | cons x Q ih =>
      cases j with
      | zero => rfl
      | succ j =>
          change (norm Q ((x + c) / 10)).1.getD j 0 =
            (Q.getD j 0 + (norm (Q.take j) ((x + c) / 10)).2) % 10
          exact ih ((x + c) / 10) j (by simpa using hj)

private theorem reverse_norm_cons (x : Nat) (Q : List Nat) (c : Nat) :
    (norm (x :: Q).reverse c).1.reverse =
      ((x + (norm Q.reverse c).2) % 10) :: (norm Q.reverse c).1.reverse := by
  simp only [List.reverse_cons, norm_append_eq, norm, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]

private theorem reverse_norm_digit_at (Q : List Nat) (c j : Nat)
    (hj : j < Q.length) :
    (norm Q.reverse c).1.reverse.getD j 0 =
      (Q.getD j 0 + (norm (Q.drop (j + 1)).reverse c).2) % 10 := by
  induction Q generalizing c j with
  | nil => simp at hj
  | cons x Q ih =>
      rw [reverse_norm_cons]
      cases j with
      | zero => rfl
      | succ j =>
          change (norm Q.reverse c).1.reverse.getD j 0 =
            (Q.getD j 0 + (norm (Q.drop (j + 1)).reverse c).2) % 10
          exact ih c j (by simpa using hj)

private theorem high_carry_bound (t : Nat) (Q : List Nat)
    (hQ : ∀ x ∈ Q, x ≤ 18) (j : Nat) : highCarry t Q j < 2 := by
  have h := norm_carry_le_one (Q.drop j).reverse (scalarCarry t)
    (fun x hx => hQ x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
    (scalarCarry_le_one t)
  exact Nat.lt_succ_of_le h


/-- The moving crop exposes raw cell d as destination cell d-1. -/
private theorem getD_drop_one (A : List Nat) (j : Nat) :
    (A.drop 1).getD j 0 = A.getD (j + 1) 0 := by
  cases A <;> rfl

private theorem moving_cell (width t : Nat) (Q Z : List Nat) (d : Nat)
    (he : edgeB width t Q Z = true)
    (hclock : clock t = 1) (hmove : advance t = 1)
    (hd0 : 0 < d) (hdw : d < width) :
    Z.getD (d - 1) 0 =
      (Q.getD d 0 + lowCarry t Q d) % 10 +
        (Q.getD (d - 1) 0 + highCarry t Q d) % 10 := by
  have hh := he
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hout⟩
  simp only [if_pos hmove, Bool.and_eq_true, decide_eq_true_eq] at hout
  have heq : (rawWindow width t Q).drop 1 = Z := hout.2
  have hdQ : d < Q.length := by omega
  have hpQ : d - 1 < Q.length := by omega
  have hindex : (d - 1) + 1 = d := by omega
  have hz : Z.getD (d - 1) 0 = (rawWindow width t Q).getD d 0 := by
    rw [← heq, getD_drop_one, hindex]
  rw [hz, rawWindow_getD width t d Q hdw,
    if_neg (by omega : clock t ≠ 0), if_neg (by omega : d ≠ 0),
    norm_digit_at Q _ d hdQ, reverse_norm_digit_at Q _ (d - 1) hpQ,
    hindex]
  rfl

/-- One shared actual-cell propagation, for either complementary carry bit. -/
private theorem complementary_nine_step
    (width t u : Nat) (Q Z : List Nat) (bit d : Nat)
    (hbit : bit ≤ 1) (he : edgeB width t Q Z = true)
    (hclock : clock t = 1) (hmove : advance t = 1)
    (hd0 : 0 < d) (hdw : d < width)
    (hnine : Q.getD (d - 1) 0 = 9)
    (hlow : lowCarry t Q d = 1 - bit)
    (hhigh : highCarry t Q d = bit)
    (htarget : highCarry u Z (d - 1) = bit) :
    Q.getD d 0 = 9 ∧ lowCarry t Q (d + 1) = 1 - bit ∧
      highCarry t Q (d + 1) = bit ∧ highCarry u Z d = bit := by
  have hh := he
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, hQlen⟩, hZlen⟩, hbQ⟩, hbZ⟩, _⟩, _⟩, _⟩
  have hQ : ∀ x ∈ Q, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hbQ
  have hZ : ∀ x ∈ Z, x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hbZ
  have hdQ : d < Q.length := by omega
  have hpZ : d - 1 < Z.length := by omega
  have hindex : (d - 1) + 1 = d := by omega
  have hq : Q.getD d 0 ≤ 18 := by
    rw [getD_at Q d hdQ]
    exact hQ _ (List.getElem_mem hdQ)
  have hsourceBound := high_carry_bound t Q hQ (d + 1)
  have htargetBound := high_carry_bound u Z hZ d
  have hsourceStep := high_carry_step t Q d hdQ
  have htargetStep := high_carry_step u Z (d - 1) hpZ
  rw [hindex] at htargetStep
  have hlowStep := low_carry_step t Q d hdQ
  have hraw := moving_cell width t Q Z d he hclock hmove hd0 hdw
  rw [hhigh] at hsourceStep
  rw [htarget] at htargetStep
  rw [hlow] at hlowStep
  rw [hlow, hnine, hhigh] at hraw
  have hcases : bit = 0 ∨ bit = 1 := by omega
  rcases hcases with rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega


/-- The complementary bits cannot persist to the common physical source endpoint. -/
private theorem complementary_nine_tail_impossible
    (width t u : Nat) (Q Z : List Nat) (bit d : Nat)
    (hbit : bit ≤ 1) (he : edgeB width t Q Z = true)
    (hclock : clock t = 1) (hmove : advance t = 1)
    (hd0 : 0 < d) (hdw : d ≤ width)
    (hnine : Q.getD (d - 1) 0 = 9)
    (hlow : lowCarry t Q d = 1 - bit)
    (hhigh : highCarry t Q d = bit)
    (htarget : highCarry u Z (d - 1) = bit) : False := by
  have stop : ∀ r d : Nat, width - d = r → 0 < d → d ≤ width →
      Q.getD (d - 1) 0 = 9 →
      lowCarry t Q d = 1 - bit →
      highCarry t Q d = bit →
      highCarry u Z (d - 1) = bit → False := by
    intro r
    induction r with
    | zero =>
        intro d hr hd0 hdw hnine hlow hhigh htarget
        have hde : d = width := by omega
        obtain ⟨_, _, _, _, hLend, hHend⟩ :=
          edge_physical_data width t Q Z he
        rw [← hde] at hLend hHend
        omega
    | succ r ih =>
        intro d hr hd0 hdw hnine hlow hhigh htarget
        have hlt : d < width := by omega
        obtain ⟨hnine', hlow', hhigh', htarget'⟩ :=
          complementary_nine_step width t u Q Z bit d hbit he
            hclock hmove hd0 hlt hnine hlow hhigh htarget
        have hindex : (d + 1) - 1 = d := by omega
        exact ih (d + 1) (by omega) (by omega) (by omega)
          (by simpa only [hindex] using hnine') hlow' hhigh'
          (by simpa only [hindex] using htarget')
  exact stop (width - d) d rfl hd0 hdw hnine hlow hhigh htarget


/-- The actual zero-high-carry nine tail cannot occur on a moving clock-one edge. -/
theorem moving_nine_tail_impossible
    (width t u : Nat) (Q Z : List Nat) (d : Nat)
    (he : edgeB width t Q Z = true)
    (hclock : clock t = 1) (hmove : advance t = 1)
    (hd0 : 0 < d) (hdw : d ≤ width)
    (hnine : Q.getD (d - 1) 0 = 9)
    (hlow : lowCarry t Q d = 1)
    (hhigh : highCarry t Q d = 0)
    (htarget : highCarry u Z (d - 1) = 0) : False :=
  complementary_nine_tail_impossible width t u Q Z 0 d (by decide)
    he hclock hmove hd0 hdw hnine hlow hhigh htarget

/-- The complementary one-high-carry nine tail is impossible on the same edge. -/
theorem moving_nine_tail_dual_impossible
    (width t u : Nat) (Q Z : List Nat) (d : Nat)
    (he : edgeB width t Q Z = true)
    (hclock : clock t = 1) (hmove : advance t = 1)
    (hd0 : 0 < d) (hdw : d ≤ width)
    (hnine : Q.getD (d - 1) 0 = 9)
    (hlow : lowCarry t Q d = 0)
    (hhigh : highCarry t Q d = 1)
    (htarget : highCarry u Z (d - 1) = 1) : False :=
  complementary_nine_tail_impossible width t u Q Z 1 d (by decide)
    he hclock hmove hd0 hdw hnine hlow hhigh htarget

#print axioms moving_nine_tail_impossible
#print axioms moving_nine_tail_dual_impossible

end W20ScalarT240.MovingNineTail
