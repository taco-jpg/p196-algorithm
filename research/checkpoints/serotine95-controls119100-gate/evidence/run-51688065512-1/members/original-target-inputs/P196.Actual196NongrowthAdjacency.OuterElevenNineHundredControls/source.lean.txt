import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Agent119EightFamilies.TemporalResidues

/-! Two genuine ordinary controls for the residual incoming119/prior100
family. The same trajectories contain head117 at time3 and head119 at time6.
The earlier three clocks are010 and000 respectively; all11 states are
divisible by11 and nonzero modulo3, and first palindrome occurs at time10.
All-time modulo99 shadows use the existing accepted TemporalResidues theorem.
No equality with or reachability from the ordinary196 orbit is asserted. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def values : Nat → List Nat
  | 0 => [7895800, 7981787, 15853684, 64489535, 118087981, 307868792, 605737495, 1200475001, 2206215022, 4411341044, 8812772188]
  | 1 => [189860000, 189928981, 379758962, 649616935, 1189233881, 3072563692, 6036216395, 11972342701, 22696670612, 44304340234, 87508680578]
  | _ => []

private def state (w t : Nat) : Nat := (values w).getD t 0
private def seed (w : Nat) : Nat := state w 0

private def row : Nat → Nat → List Nat
  | 0, 0 => [0, 0, 8, 5, 9, 8, 7]
  | 0, 1 => [7, 8, 7, 1, 8, 9, 7]
  | 0, 2 => [4, 8, 6, 3, 5, 8, 5, 1]
  | 0, 3 => [5, 3, 5, 9, 8, 4, 4, 6]
  | 0, 4 => [1, 8, 9, 7, 8, 0, 8, 1, 1]
  | 0, 5 => [2, 9, 7, 8, 6, 8, 7, 0, 3]
  | 0, 6 => [5, 9, 4, 7, 3, 7, 5, 0, 6]
  | 0, 7 => [1, 0, 0, 5, 7, 4, 0, 0, 2, 1]
  | 0, 8 => [2, 2, 0, 5, 1, 2, 6, 0, 2, 2]
  | 0, 9 => [4, 4, 0, 1, 4, 3, 1, 1, 4, 4]
  | 0, 10 => [8, 8, 1, 2, 7, 7, 2, 1, 8, 8]
  | 1, 0 => [0, 0, 0, 0, 6, 8, 9, 8, 1]
  | 1, 1 => [1, 8, 9, 8, 2, 9, 9, 8, 1]
  | 1, 2 => [2, 6, 9, 8, 5, 7, 9, 7, 3]
  | 1, 3 => [5, 3, 9, 6, 1, 6, 9, 4, 6]
  | 1, 4 => [1, 8, 8, 3, 3, 2, 9, 8, 1, 1]
  | 1, 5 => [2, 9, 6, 3, 6, 5, 2, 7, 0, 3]
  | 1, 6 => [5, 9, 3, 6, 1, 2, 6, 3, 0, 6]
  | 1, 7 => [1, 0, 7, 2, 4, 3, 2, 7, 9, 1, 1]
  | 1, 8 => [2, 1, 6, 0, 7, 6, 6, 9, 6, 2, 2]
  | 1, 9 => [4, 3, 2, 0, 4, 3, 4, 0, 3, 4, 4]
  | 1, 10 => [8, 7, 5, 0, 8, 6, 8, 0, 5, 7, 8]
  | _, _ => []

private def digits (w t i : Nat) : Nat := (row w t).getD i 0
private def width (w t : Nat) : Nat := (row w t).length

private def widths : Nat → List Nat
  | 0 => [7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10]
  | 1 => [9, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11]
  | _ => []

private def clocks : Nat → List Nat
  | 0 => [0, 1, 0, 1, 0, 0, 1, 0, 0, 0]
  | 1 => [0, 0, 0, 1, 0, 0, 1, 0, 0, 0]
  | _ => []

private def outerHeads : Nat → List Nat
  | 0 => [7, 14, 5, 11, 2, 5, 11]
  | 1 => [1, 2, 5, 11, 2, 5, 11]
  | _ => []

private def secondHeads : Nat → List Nat
  | 0 => [8, 17, 13, 7, 9, 9, 9]
  | 1 => [8, 16, 13, 7, 9, 9, 9]
  | _ => []

private theorem positive_distinct_seeds :
    ∀ w : Fin 2, 0 < seed w.val ∧ seed w.val ≠ 196 := by
  decide +kernel

private theorem exact_trajectories :
    ∀ w : Fin 2, ∀ t : Fin 11,
      orbit (seed w.val) t.val = state w.val t.val := by
  decide +kernel

private theorem finite_heads :
    ∀ w : Fin 2, ∀ t : Fin 11,
      0 < width w.val t.val ∧ width w.val t.val ≤ 11 ∧
      0 < digits w.val t.val (width w.val t.val - 1) ∧
      value (digits w.val t.val) (width w.val t.val) = state w.val t.val := by
  decide +kernel

private theorem finite_digits :
    ∀ w : Fin 2, ∀ t : Fin 11, ∀ i : Fin 11,
      digits w.val t.val i.val ≤ 9 := by
  decide +kernel

private theorem canonical_trajectories (w : Fin 2) (t : Nat) (ht : t < 11) :
    Canonical (orbit (seed w.val) t) (digits w.val t) (width w.val t) := by
  let tt : Fin 11 := ⟨t, ht⟩
  have hh := finite_heads w tt
  refine ⟨hh.1, ?_, hh.2.2.1, ?_⟩
  · intro i hi
    exact finite_digits w tt ⟨i, Nat.lt_of_lt_of_le hi hh.2.1⟩
  · exact hh.2.2.2.trans (exact_trajectories w tt).symm

private theorem exact_widths :
    ∀ w : Fin 2, ∀ t : Fin 11,
      width w.val t.val = (widths w.val).getD t.val 0 := by
  decide +kernel

private theorem actual_clocks :
    ∀ w : Fin 2, ∀ t : Fin 10,
      carry (columnSum (digits w.val t.val) (width w.val t.val))
        (width w.val t.val) = (clocks w.val).getD t.val 0 := by
  decide +kernel

private theorem finite_arithmetic :
    ∀ w : Fin 2, ∀ t : Fin 11,
      11 ∣ state w.val t.val ∧ state w.val t.val % 3 ≠ 0 := by
  decide +kernel

private theorem orbit_arithmetic (w : Fin 2) (t : Nat) (ht : t < 11) :
    11 ∣ orbit (seed w.val) t ∧ orbit (seed w.val) t % 3 ≠ 0 := by
  rw [exact_trajectories w ⟨t, ht⟩]
  exact finite_arithmetic w ⟨t, ht⟩

private theorem actual_heads :
    ∀ w : Fin 2, ∀ t : Fin 7,
      2 ≤ width w.val t.val ∧
      columnSum (digits w.val t.val) (width w.val t.val) 0 =
        (outerHeads w.val).getD t.val 0 ∧
      columnSum (digits w.val t.val) (width w.val t.val) 1 =
        (secondHeads w.val).getD t.val 0 := by
  decide +kernel

private theorem finite_nonpalindromes :
    ∀ w : Fin 2, ∀ t : Fin 10, ¬ Palindrome (state w.val t.val) := by
  decide +kernel

private theorem finite_final_palindromes :
    ∀ w : Fin 2, Palindrome (state w.val 10) := by
  decide +kernel

private theorem first_hit_ten (w : Fin 2) :
    Palindrome (orbit (seed w.val) 10) ∧
    ∀ t : Nat, t < 10 → ¬ Palindrome (orbit (seed w.val) t) := by
  constructor
  · rw [exact_trajectories w ⟨10, by decide⟩]
    exact finite_final_palindromes w
  · intro t ht
    rw [exact_trajectories w ⟨t, by omega⟩]
    exact finite_nonpalindromes w ⟨t, ht⟩

private theorem realized_control (w : Fin 2) :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < seed w.val ∧ seed w.val ≠ 196 ∧
      (∀ t : Fin 11, orbit (seed w.val) t.val = (values w.val).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        Canonical (orbit (seed w.val) t) (d t) (W t)) ∧
      (∀ t : Fin 11, W t.val = (widths w.val).getD t.val 0) ∧
      (∀ t : Fin 10,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (clocks w.val).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        11 ∣ orbit (seed w.val) t ∧ orbit (seed w.val) t % 3 ≠ 0) ∧
      (∀ t : Fin 7,
        2 ≤ W t.val ∧
        columnSum (d t.val) (W t.val) 0 = (outerHeads w.val).getD t.val 0 ∧
        columnSum (d t.val) (W t.val) 1 = (secondHeads w.val).getD t.val 0) ∧
      Palindrome (orbit (seed w.val) 10) ∧
      (∀ t : Nat, t < 10 → ¬ Palindrome (orbit (seed w.val) t)) := by
  refine ⟨digits w.val, width w.val,
    (positive_distinct_seeds w).1, (positive_distinct_seeds w).2,
    exact_trajectories w, canonical_trajectories w, exact_widths w,
    actual_clocks w, orbit_arithmetic w, actual_heads w,
    (first_hit_ten w).1, (first_hit_ten w).2⟩

/-- Earlier010, then the SAME117-to119 clock100, then1000; first palindrome10. -/
theorem prior010_then100_control :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < 7895800 ∧ 7895800 ≠ 196 ∧
      (∀ t : Fin 11, orbit 7895800 t.val =
        ([7895800, 7981787, 15853684, 64489535, 118087981, 307868792, 605737495, 1200475001, 2206215022, 4411341044, 8812772188] : List Nat).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        Canonical (orbit 7895800 t) (d t) (W t)) ∧
      (∀ t : Fin 11, W t.val =
        ([7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10] : List Nat).getD t.val 0) ∧
      (∀ t : Fin 10,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          ([0, 1, 0, 1, 0, 0, 1, 0, 0, 0] : List Nat).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        11 ∣ orbit 7895800 t ∧ orbit 7895800 t % 3 ≠ 0) ∧
      (∀ t : Fin 7,
        2 ≤ W t.val ∧
        columnSum (d t.val) (W t.val) 0 =
          ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD t.val 0 ∧
        columnSum (d t.val) (W t.val) 1 =
          ([8, 17, 13, 7, 9, 9, 9] : List Nat).getD t.val 0) ∧
      Palindrome (orbit 7895800 10) ∧
      (∀ t : Nat, t < 10 → ¬ Palindrome (orbit 7895800 t)) := by
  have h := realized_control (⟨0, by decide⟩ : Fin 2)
  have hs : seed 0 = 7895800 := rfl
  rw [hs] at h
  exact h

/-- Earlier000, then the SAME117-to119 clock100, then1000; first palindrome10. -/
theorem prior000_then100_control :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < 189860000 ∧ 189860000 ≠ 196 ∧
      (∀ t : Fin 11, orbit 189860000 t.val =
        ([189860000, 189928981, 379758962, 649616935, 1189233881, 3072563692, 6036216395, 11972342701, 22696670612, 44304340234, 87508680578] : List Nat).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        Canonical (orbit 189860000 t) (d t) (W t)) ∧
      (∀ t : Fin 11, W t.val =
        ([9, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11] : List Nat).getD t.val 0) ∧
      (∀ t : Fin 10,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0] : List Nat).getD t.val 0) ∧
      (∀ t : Nat, t < 11 →
        11 ∣ orbit 189860000 t ∧ orbit 189860000 t % 3 ≠ 0) ∧
      (∀ t : Fin 7,
        2 ≤ W t.val ∧
        columnSum (d t.val) (W t.val) 0 =
          ([1, 2, 5, 11, 2, 5, 11] : List Nat).getD t.val 0 ∧
        columnSum (d t.val) (W t.val) 1 =
          ([8, 16, 13, 7, 9, 9, 9] : List Nat).getD t.val 0) ∧
      Palindrome (orbit 189860000 10) ∧
      (∀ t : Nat, t < 10 → ¬ Palindrome (orbit 189860000 t)) := by
  have h := realized_control (⟨1, by decide⟩ : Fin 2)
  have hs : seed 1 = 189860000 := rfl
  rw [hs] at h
  exact h

private theorem shadow_from_accepted_temporal
    (n s m t : Nat) (hn : 11 ∣ n) (hm : 11 ∣ m)
    (hbase : orbit 196 s = m) (hres : n % 99 = m % 99) :
    orbit n t % 99 = orbit 196 (t + s) % 99 := by
  have hshift : orbit 196 (t + s) = orbit m t := by
    calc
      orbit 196 (t + s) = orbit (orbit 196 s) t := by
        rw [Nat.add_comm t s, LychrelCertificates.orbit_add]
      _ = orbit m t := by rw [hbase]
  rw [hshift]
  calc
    orbit n t % 99 = (2 ^ t * n) % 99 :=
      Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 n t hn
    _ = (2 ^ t * m) % 99 := by
      simp only [Nat.mul_mod, Nat.mod_mod, hres]
    _ = orbit m t % 99 :=
      (Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 m t hm).symm

/-- The entire7895800 orbit has the modulo99 phase of the196 orbit shifted8. -/
theorem prior010_all_time_mod99_shadow (t : Nat) :
    orbit 7895800 t % 99 = orbit 196 (t + 8) % 99 := by
  exact shadow_from_accepted_temporal 7895800 8 1067869 t
    (by decide) (by decide) (by decide +kernel) (by decide)

/-- The entire189860000 orbit has the modulo99 phase of the196 orbit shifted7. -/
theorem prior000_all_time_mod99_shadow (t : Nat) :
    orbit 189860000 t % 99 = orbit 196 (t + 7) % 99 := by
  exact shadow_from_accepted_temporal 189860000 7 187088 t
    (by decide) (by decide) (by decide +kernel) (by decide)

#print axioms prior010_then100_control
#print axioms prior000_then100_control
#print axioms prior010_all_time_mod99_shadow
#print axioms prior000_all_time_mod99_shadow
end P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls
