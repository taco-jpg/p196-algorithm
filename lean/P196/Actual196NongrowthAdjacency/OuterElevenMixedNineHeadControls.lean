import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Two additional literal-seed controls for the mixed010/outer-eleven-second-nine
branch. The predecessor U is at time1, hence is an actual successor, and Q is
at time4. All nine states are divisible by11 and nonzero modulo3. Neither
endpoint asserts reachability from196. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenMixedNineHeadControls
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def values : Nat → List Nat
  | 0 => [36350050, 41355413, 72810727, 145512554, 600728095, 1191555101, 2207107012, 4314124034, 8618338168]
  | 1 => [3994100, 4009093, 7918097, 15826294, 65089145, 119287201, 222070112, 433140334, 866181668]
  | _ => []

private def state (w t : Nat) : Nat := (values w).getD t 0
private def seed (w : Nat) : Nat := state w 0

private def row : Nat → Nat → List Nat
  | 0, 0 => [0,5,0,0,5,3,6,3]
  | 0, 1 => [3,1,4,5,5,3,1,4]
  | 0, 2 => [7,2,7,0,1,8,2,7]
  | 0, 3 => [4,5,5,2,1,5,5,4,1]
  | 0, 4 => [5,9,0,8,2,7,0,0,6]
  | 0, 5 => [1,0,1,5,5,5,1,9,1,1]
  | 0, 6 => [2,1,0,7,0,1,7,0,2,2]
  | 0, 7 => [4,3,0,4,2,1,4,1,3,4]
  | 0, 8 => [8,6,1,8,3,3,8,1,6,8]
  | 1, 0 => [0,0,1,4,9,9,3]
  | 1, 1 => [3,9,0,9,0,0,4]
  | 1, 2 => [7,9,0,8,1,9,7]
  | 1, 3 => [4,9,2,6,2,8,5,1]
  | 1, 4 => [5,4,1,9,8,0,5,6]
  | 1, 5 => [1,0,2,7,8,2,9,1,1]
  | 1, 6 => [2,1,1,0,7,0,2,2,2]
  | 1, 7 => [4,3,3,0,4,1,3,3,4]
  | 1, 8 => [8,6,6,1,8,1,6,6,8]
  | _, _ => []

private def digits (w t i : Nat) : Nat := (row w t).getD i 0
private def width (w t : Nat) : Nat := (row w t).length

private def residues : Nat → List Nat
  | 0 => [4,8,7,5,1,2,4,8,7]
  | 1 => [8,7,5,1,2,4,8,7,5]
  | _ => []

private theorem positive_seeds : ∀ w : Fin 2, 0 < seed w.val := by
  decide +kernel

private theorem exact_trajectories :
    ∀ w : Fin 2, ∀ t : Fin 9,
      orbit (seed w.val) t.val = state w.val t.val := by
  decide +kernel

private theorem finite_heads :
    ∀ w : Fin 2, ∀ t : Fin 9,
      0 < width w.val t.val ∧ width w.val t.val ≤ 10 ∧
      0 < digits w.val t.val (width w.val t.val - 1) ∧
      value (digits w.val t.val) (width w.val t.val) = state w.val t.val := by
  decide +kernel

private theorem finite_digits :
    ∀ w : Fin 2, ∀ t : Fin 9, ∀ i : Fin 10,
      digits w.val t.val i.val ≤ 9 := by
  decide +kernel

private theorem canonical_trajectories (w : Fin 2) (t : Nat) (ht : t < 9) :
    Canonical (orbit (seed w.val) t) (digits w.val t) (width w.val t) := by
  let tt : Fin 9 := ⟨t, ht⟩
  have hh := finite_heads w tt
  refine ⟨hh.1, ?_, hh.2.2.1, ?_⟩
  · intro i hi
    exact finite_digits w tt ⟨i, Nat.lt_of_lt_of_le hi hh.2.1⟩
  · exact hh.2.2.2.trans (exact_trajectories w tt).symm

private theorem actual_clocks :
    ∀ w : Fin 2, ∀ t : Fin 8,
      carry (columnSum (digits w.val t.val) (width w.val t.val))
        (width w.val t.val) =
      (if t.val = 2 ∨ t.val = 4 then 1 else 0) := by
  decide +kernel

private theorem finite_arithmetic :
    ∀ w : Fin 2, ∀ t : Fin 9,
      11 ∣ state w.val t.val ∧ state w.val t.val % 3 ≠ 0 ∧
      state w.val t.val % 9 = (residues w.val).getD t.val 0 := by
  decide +kernel

private theorem orbit_arithmetic (w : Fin 2) (t : Nat) (ht : t < 9) :
    11 ∣ orbit (seed w.val) t ∧ orbit (seed w.val) t % 3 ≠ 0 ∧
    orbit (seed w.val) t % 9 = (residues w.val).getD t 0 := by
  rw [exact_trajectories w ⟨t, ht⟩]
  exact finite_arithmetic w ⟨t, ht⟩

private theorem finite_control_heads :
    ∀ w : Fin 2,
      (4 ≤ width w.val 1 ∧
        columnSum (digits w.val 1) (width w.val 1) 0 = 7 ∧
        columnSum (digits w.val 1) (width w.val 1) 1 =
          (if w.val = 0 then 2 else 9) ∧
        columnSum (digits w.val 1) (width w.val 1) 2 =
          (if w.val = 0 then 7 else 0) ∧
        columnSum (digits w.val 1) (width w.val 1) 3 =
          (if w.val = 0 then 10 else 18)) ∧
      (3 ≤ width w.val 4 ∧
        columnSum (digits w.val 4) (width w.val 4) 0 = 11 ∧
        columnSum (digits w.val 4) (width w.val 4) 1 = 9 ∧
        columnSum (digits w.val 4) (width w.val 4) 2 =
          (if w.val = 0 then 0 else 1)) := by
  decide +kernel

private theorem finite_nonpalindromes :
    ∀ w : Fin 2, ∀ t : Fin 8, ¬ Palindrome (state w.val t.val) := by
  decide +kernel

private theorem finite_final_palindromes :
    ∀ w : Fin 2, Palindrome (state w.val 8) := by
  decide +kernel

private theorem first_hit_eight (w : Fin 2) :
    Palindrome (orbit (seed w.val) 8) ∧
    ∀ t : Nat, t < 8 → ¬ Palindrome (orbit (seed w.val) t) := by
  constructor
  · rw [exact_trajectories w ⟨8, by decide⟩]
    exact finite_final_palindromes w
  · intro t ht
    rw [exact_trajectories w ⟨t, by omega⟩]
    exact finite_nonpalindromes w ⟨t, ht⟩

private theorem realized_control (w : Fin 2) :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < (seed w.val) ∧
      (∀ t : Nat, t < 9 → Canonical (orbit (seed w.val) t) (d t) (W t)) ∧
      (∀ t : Fin 8,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 2 ∨ t.val = 4 then 1 else 0)) ∧
      (∀ t : Nat, t < 9 →
        11 ∣ orbit (seed w.val) t ∧ orbit (seed w.val) t % 3 ≠ 0 ∧
        orbit (seed w.val) t % 9 = (residues w.val).getD t 0) ∧
      (4 ≤ W 1 ∧
        columnSum (d 1) (W 1) 0 = 7 ∧
        columnSum (d 1) (W 1) 1 = (if w.val = 0 then 2 else 9) ∧
        columnSum (d 1) (W 1) 2 = (if w.val = 0 then 7 else 0) ∧
        columnSum (d 1) (W 1) 3 = (if w.val = 0 then 10 else 18)) ∧
      (3 ≤ W 4 ∧
        columnSum (d 4) (W 4) 0 = 11 ∧
        columnSum (d 4) (W 4) 1 = 9 ∧
        columnSum (d 4) (W 4) 2 = (if w.val = 0 then 0 else 1)) ∧
      Palindrome (orbit (seed w.val) 8) ∧
      (∀ t : Nat, t < 8 → ¬ Palindrome (orbit (seed w.val) t)) := by
  refine ⟨digits w.val, width w.val, positive_seeds w,
    canonical_trajectories w, actual_clocks w, orbit_arithmetic w,
    (finite_control_heads w).1, (finite_control_heads w).2,
    (first_hit_eight w).1, (first_hit_eight w).2⟩

/-- A literal positive seed realizes the specified predecessor and target heads
on one canonical nine-row orbit, with first palindrome exactly at time8. -/
theorem predecessor_head_two_control :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < 36350050 ∧
      (∀ t : Nat, t < 9 → Canonical (orbit 36350050 t) (d t) (W t)) ∧
      (∀ t : Fin 8,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 2 ∨ t.val = 4 then 1 else 0)) ∧
      (∀ t : Nat, t < 9 →
        11 ∣ orbit 36350050 t ∧ orbit 36350050 t % 3 ≠ 0 ∧
        orbit 36350050 t % 9 = ([4, 8, 7, 5, 1, 2, 4, 8, 7] : List Nat).getD t 0) ∧
      (4 ≤ W 1 ∧
        columnSum (d 1) (W 1) 0 = 7 ∧
        columnSum (d 1) (W 1) 1 = 2 ∧
        columnSum (d 1) (W 1) 2 = 7 ∧
        columnSum (d 1) (W 1) 3 = 10) ∧
      (3 ≤ W 4 ∧
        columnSum (d 4) (W 4) 0 = 11 ∧
        columnSum (d 4) (W 4) 1 = 9 ∧
        columnSum (d 4) (W 4) 2 = 0) ∧
      Palindrome (orbit 36350050 8) ∧
      (∀ t : Nat, t < 8 → ¬ Palindrome (orbit 36350050 t)) := by
  have h := realized_control (⟨0, by decide⟩ : Fin 2)
  have hs : seed 0 = 36350050 := rfl
  rw [hs] at h
  exact h

/-- A literal positive seed realizes the specified predecessor and target heads
on one canonical nine-row orbit, with first palindrome exactly at time8. -/
theorem predecessor_head_nine_control :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < 3994100 ∧
      (∀ t : Nat, t < 9 → Canonical (orbit 3994100 t) (d t) (W t)) ∧
      (∀ t : Fin 8,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 2 ∨ t.val = 4 then 1 else 0)) ∧
      (∀ t : Nat, t < 9 →
        11 ∣ orbit 3994100 t ∧ orbit 3994100 t % 3 ≠ 0 ∧
        orbit 3994100 t % 9 = ([8, 7, 5, 1, 2, 4, 8, 7, 5] : List Nat).getD t 0) ∧
      (4 ≤ W 1 ∧
        columnSum (d 1) (W 1) 0 = 7 ∧
        columnSum (d 1) (W 1) 1 = 9 ∧
        columnSum (d 1) (W 1) 2 = 0 ∧
        columnSum (d 1) (W 1) 3 = 18) ∧
      (3 ≤ W 4 ∧
        columnSum (d 4) (W 4) 0 = 11 ∧
        columnSum (d 4) (W 4) 1 = 9 ∧
        columnSum (d 4) (W 4) 2 = 1) ∧
      Palindrome (orbit 3994100 8) ∧
      (∀ t : Nat, t < 8 → ¬ Palindrome (orbit 3994100 t)) := by
  have h := realized_control (⟨1, by decide⟩ : Fin 2)
  have hs : seed 1 = 3994100 := rfl
  rw [hs] at h
  exact h

#print axioms predecessor_head_two_control
#print axioms predecessor_head_nine_control
end P196.Actual196NongrowthAdjacency.OuterElevenMixedNineHeadControls
