import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Two actual first-hit witnesses for the mixed010/outer-eleven-second-nine
branch followed by1000. The stronger seed is divisible by11 and has residue4
modulo9. These are other positive seeds, not the original196 orbit. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def values : Nat → List Nat
  | 0 => [76700, 77467, 153944, 603295, 1195601, 2261512, 4413134, 8726278]
  | 1 => [719950, 779867, 1548844, 6037295, 11964601, 22611512, 44123134, 87255278]
  | _ => []

def state (w t : Nat) : Nat := (values w).getD t 0
def seed (w : Nat) : Nat := state w 0

def row : Nat → Nat → List Nat
  | 0, 0 => [0,0,7,6,7]
  | 0, 1 => [7,6,4,7,7]
  | 0, 2 => [4,4,9,3,5,1]
  | 0, 3 => [5,9,2,3,0,6]
  | 0, 4 => [1,0,6,5,9,1,1]
  | 0, 5 => [2,1,5,1,6,2,2]
  | 0, 6 => [4,3,1,3,1,4,4]
  | 0, 7 => [8,7,2,6,2,7,8]
  | 1, 0 => [0,5,9,9,1,7]
  | 1, 1 => [7,6,8,9,7,7]
  | 1, 2 => [4,4,8,8,4,5,1]
  | 1, 3 => [5,9,2,7,3,0,6]
  | 1, 4 => [1,0,6,4,6,9,1,1]
  | 1, 5 => [2,1,5,1,1,6,2,2]
  | 1, 6 => [4,3,1,3,2,1,4,4]
  | 1, 7 => [8,7,2,5,5,2,7,8]
  | _, _ => []

def digits (w t i : Nat) : Nat := (row w t).getD i 0
def width (w t : Nat) : Nat := (row w t).length

/-- Literal ordinary reverse-and-add values; both complete eight-state
trajectories are checked directly by kernel reduction. -/
theorem exact_trajectories :
    ∀ w : Fin 2, ∀ t : Fin 8,
      orbit (seed w.val) t.val = state w.val t.val := by
  decide +kernel

private theorem finite_heads :
    ∀ w : Fin 2, ∀ t : Fin 8,
      0 < width w.val t.val ∧ width w.val t.val ≤ 8 ∧
      0 < digits w.val t.val (width w.val t.val - 1) ∧
      value (digits w.val t.val) (width w.val t.val) = state w.val t.val := by
  decide +kernel

private theorem finite_digits :
    ∀ w : Fin 2, ∀ t : Fin 8, ∀ i : Fin 8,
      digits w.val t.val i.val ≤ 9 := by
  decide +kernel

/-- Every row is canonical for the SAME numeric trajectory, including
all intermediate states and changing widths. -/
theorem canonical_trajectories (w : Fin 2) (t : Nat) (ht : t < 8) :
    Canonical (orbit (seed w.val) t) (digits w.val t) (width w.val t) := by
  let tt : Fin 8 := ⟨t, ht⟩
  have hh := finite_heads w tt
  refine ⟨hh.1, ?_, hh.2.2.1, ?_⟩
  · intro i hi
    exact finite_digits w tt ⟨i, Nat.lt_of_lt_of_le hi hh.2.1⟩
  · exact hh.2.2.2.trans (exact_trajectories w tt).symm

/-- Actual terminal carries are0,1,0,1,0,0,0 on these canonical rows. -/
theorem actual_clocks :
    ∀ w : Fin 2, ∀ t : Fin 7,
      carry (columnSum (digits w.val t.val) (width w.val t.val))
        (width w.val t.val) =
      (if t.val = 1 ∨ t.val = 3 then 1 else 0) := by
  decide +kernel

/-- At time3 both exact orbits have physical pair prefix(11,9,5). -/
theorem target_prefixes :
    ∀ w : Fin 2,
      Prefix (columnSum (digits w.val 3) (width w.val 3))
        (width w.val 3) 11 9 5 := by
  unfold Prefix
  decide +kernel

private theorem finite_nonpalindromes :
    ∀ w : Fin 2, ∀ t : Fin 7, ¬ Palindrome (state w.val t.val) := by
  decide +kernel

/-- Time7 is the first palindrome, including the initial-time boundary. -/
theorem first_hit_seven (w : Fin 2) :
    Palindrome (orbit (seed w.val) 7) ∧
    ∀ t : Nat, t < 7 → ¬ Palindrome (orbit (seed w.val) t) := by
  constructor
  · rw [exact_trajectories w ⟨7, by decide⟩]
    have hwlt := w.isLt
    have hw : w.val = 0 ∨ w.val = 1 := by omega
    rcases hw with h | h <;> rw [h] <;> decide +kernel
  · intro t ht
    rw [exact_trajectories w ⟨t, by omega⟩]
    exact finite_nonpalindromes w ⟨t, ht⟩

/-- The stronger ordinary seed is divisible by11 and has residue4 modulo9.
No reachability from196 is claimed. -/
theorem strong_seed_congruences :
    seed 1 = 719950 ∧ 11 ∣ seed 1 ∧ seed 1 % 9 = 4 := by
  decide +kernel

/-- The whole mixed branch is physically realizable, even after these
arithmetic conditions are added. A universal positive-seed exclusion is false. -/
theorem realized_with_congruences :
    ∃ (n : Nat) (d : Nat → Nat → Nat) (W : Nat → Nat),
      0 < n ∧ 11 ∣ n ∧ n % 9 = 4 ∧
      (∀ t : Nat, t < 8 → Canonical (orbit n t) (d t) (W t)) ∧
      (∀ t : Fin 7,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 1 ∨ t.val = 3 then 1 else 0)) ∧
      Prefix (columnSum (d 3) (W 3)) (W 3) 11 9 5 ∧
      Palindrome (orbit n 7) ∧
      (∀ t : Nat, t < 7 → ¬ Palindrome (orbit n t)) := by
  refine ⟨seed 1, digits 1, width 1, by decide,
    strong_seed_congruences.2.1, strong_seed_congruences.2.2, ?_⟩
  exact ⟨canonical_trajectories ⟨1, by decide⟩,
    actual_clocks ⟨1, by decide⟩, target_prefixes ⟨1, by decide⟩,
    (first_hit_seven ⟨1, by decide⟩).1,
    (first_hit_seven ⟨1, by decide⟩).2⟩

#print axioms exact_trajectories
#print axioms canonical_trajectories
#print axioms actual_clocks
#print axioms target_prefixes
#print axioms first_hit_seven
#print axioms strong_seed_congruences
#print axioms realized_with_congruences
end P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness
