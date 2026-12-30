import P196.P8ReturnReachability.Admissibility

/-! A cyclic choice of phase-zero cut for the rec0 complete return problem.
All equalities are equalities of whole raw coefficient lists. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

abbrev Bounded (C : List Nat) := ∀ x ∈ C, x ≤ 18

/-- One count adds a full phase-zero tile at each end. -/
def frame (k : Nat) (C : List Nat) : List Nat :=
  rp (tile 0) k ++ C ++ rp (tile 0).reverse k

/-- Phase-zero cuts occur every eight ordinary additions. -/
def cut (i : Nat) (C : List Nat) : List Nat := coreIter 0 C (8 * i)

def Primitive (C : List Nat) : Prop := ∀ D, C ≠ frame 1 D

@[simp] theorem frame_zero (C : List Nat) : frame 0 C = C := by
  simp [frame]

theorem frame_length (k : Nat) (C : List Nat) :
    (frame k C).length = C.length + 40 * k := by
  simp only [frame, List.length_append, length_rp, List.length_reverse,
    (phase_bounds (0 : Fin 8)).2.1]
  omega

theorem frame_add (a b : Nat) (C : List Nat) :
    frame (a + b) C = frame a (frame b C) := by
  have h : rp (tile 0).reverse (a + b) =
      rp (tile 0).reverse b ++ rp (tile 0).reverse a := by
    rw [Nat.add_comm, MovingWall.rp_add]
  simp only [frame, h, MovingWall.rp_add, List.append_assoc]

theorem frame_cancel (k : Nat) {C D : List Nat}
    (h : frame k C = frame k D) : C = D := by
  unfold frame at h
  exact List.append_inj_right (List.append_inj_left' h rfl) rfl

theorem frame_inner {C D : List Nat} {k : Nat} (h : C = frame k D)
    (hb : Bounded C) : Bounded D := by
  intro x hx
  exact hb x (by rw [h]; simp [frame, hx])

theorem frame_bounded (k : Nat) {C : List Nat} (hb : Bounded C) :
    Bounded (frame k C) := by
  induction k with
  | zero => simpa only [frame_zero] using hb
  | succ k ih =>
    rw [Nat.add_comm, frame_add]
    intro x hx
    simp only [frame, rp_succ, rp_zero, List.append_nil, List.mem_append,
      List.mem_reverse] at hx
    rcases hx with (h | h) | h
    · exact tile_bounded 0 _ h
    · exact ih x (by simpa only [frame, List.mem_append] using h)
    · exact tile_bounded 0 _ h

theorem cut_length (i : Nat) (C : List Nat) :
    (cut i C).length = C.length + 324 * i := by
  rw [cut, coreIter_zero_length]
  omega

theorem cut_bounded (i : Nat) {C : List Nat} (h : Bounded C) :
    Bounded (cut i C) :=
  coreIter_bounded 0 C h _

theorem cut_template (i k : Nat) {C : List Nat} (h : Bounded C) :
    wordIter (8 * i) (template 0 (8 * i + k) C) =
      template 0 k (cut i C) := by
  rw [wordIter_template 0 C h, phaseIter_period 0 _ (show 8 ∣ 8 * i from ⟨i, rfl⟩)]
  rfl

theorem cut_add (i j : Nat) {C : List Nat} (h : Bounded C) :
    cut (i + j) C = cut j (cut i C) := by
  apply template_injective_core 0 0
  rw [← cut_template _ _ h, ← cut_template _ _ (cut_bounded i h), Nat.mul_add,
      wordIter_add, Nat.add_assoc, cut_template i _ h]

theorem cut_frame (i k : Nat) {C : List Nat} (h : Bounded C) :
    cut i (frame k C) = frame k (cut i C) := by
  apply template_injective_core 0 0
  rw [← cut_template i 0 (frame_bounded k h)]
  change wordIter (8 * i)
    (template 0 (8 * i + 0) (rp (tile 0) k ++ C ++ rp (tile 0).reverse k)) =
    template 0 0 (rp (tile 0) k ++ cut i C ++ rp (tile 0).reverse k)
  rw [← template_add_core, ← template_add_core, Nat.add_zero, Nat.zero_add]
  exact cut_template i k h

theorem primitive_factor (C : List Nat) :
    ∃ k D, C = frame k D ∧ Primitive D := by
  by_cases h : ∃ E, C = frame 1 E
  · obtain ⟨E, he⟩ := h
    have hs : E.length < C.length := by rw [he, frame_length]; omega
    obtain ⟨k, D, hk, hp⟩ := primitive_factor E
    exact ⟨1 + k, D, by rw [frame_add, he, hk], hp⟩
  · exact ⟨0, C, (frame_zero C).symm, fun E he => h ⟨E, he⟩⟩
termination_by C.length

private theorem attained (P : Nat → Prop) (b : Nat) (hex : ∃ n, n ≤ b ∧ P n) :
    ∃ n, P n ∧ ∀ m, m ≤ b → P m → m ≤ n := by
  induction b with
  | zero =>
    obtain ⟨n, _, hn⟩ := hex
    exact ⟨n, hn, by intros; omega⟩
  | succ b ih =>
    by_cases hp : P (b + 1)
    · exact ⟨b + 1, hp, fun _ h _ => h⟩
    · have drop : ∀ m, m ≤ b + 1 → P m → m ≤ b := by
        intro m h hm
        have : m ≠ b + 1 := fun e => hp (e ▸ hm)
        omega
      obtain ⟨m, hm, hP⟩ := hex
      obtain ⟨n, hn, hmax⟩ := ih ⟨m, drop m hm hP, hP⟩
      exact ⟨n, hn, fun k hk hp' => hmax k (drop k hk hp') hp'⟩

/-- One common centre is longest after complete tiles have been removed
at each of the N phase-zero cuts. No minimality of N is required. -/
theorem longest (C : List Nat) (N : Nat) (hN : 0 < N) :
    ∃ i a D, i < N ∧ cut i C = frame a D ∧ Primitive D ∧
      ∀ j, j < N → ∀ b E, cut j C = frame b E → Primitive E →
        E.length ≤ D.length := by
  let P := fun n => ∃ i a D, i < N ∧ cut i C = frame a D ∧ Primitive D ∧
    D.length = n
  have bound : ∀ n, P n → n ≤ C.length + 324 * N := by
    rintro n ⟨i, a, D, hi, ha, _, rfl⟩
    have h := congrArg List.length ha
    rw [cut_length, frame_length] at h
    omega
  obtain ⟨b, E, he, hp⟩ := primitive_factor (cut 0 C)
  have h : P E.length := ⟨0, b, E, hN, he, hp, rfl⟩
  obtain ⟨n, ⟨i, a, D, hi, ha, hd, rfl⟩, hm⟩ :=
    attained P _ ⟨_, bound _ h, h⟩
  refine ⟨i, a, D, hi, ha, hd, ?_⟩
  intro j hj k F hF hprim
  have h' : P F.length := ⟨j, k, F, hj, hF, hprim, rfl⟩
  exact hm _ (bound _ h') h'

end Rec0Rotation
