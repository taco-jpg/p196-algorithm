import P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness
import P196.Agent119EightFamilies.TemporalResidues

/-! A genuine earlier predecessor for the realized mixed010/outer11-second9
branch. The shared tail is transported from the original witness package.
This concerns seed99407, not reachability from the original196 orbit. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenMixedNineEarlierWitness
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
open P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def historyDigits : Nat → Nat → Nat
  | 0, i => ([7,0,4,9,9] : List Nat).getD i 0
  | 1, i => ([6,0,9,9,6,1] : List Nat).getD i 0
  | k + 2, i => digits 1 (k + 1) i

def historyWidth : Nat → Nat
  | 0 => 5
  | 1 => 6
  | k + 2 => width 1 (k + 1)

/-- After two steps the new trajectory joins the SAME existing tail.
The equality holds for every later time, not just the finite displayed rows. -/
theorem tail_alignment (k : Nat) :
    orbit 99407 (k + 2) = orbit (seed 1) (k + 1) := by
  have hbase : orbit 99407 2 = orbit (seed 1) 1 := by
    decide +kernel
  calc
    orbit 99407 (k + 2) = orbit (orbit 99407 2) k := by
      rw [Nat.add_comm k 2, LychrelCertificates.orbit_add]
    _ = orbit (orbit (seed 1) 1) k := by rw [hbase]
    _ = orbit (seed 1) (k + 1) := by
      rw [← LychrelCertificates.orbit_add, Nat.add_comm 1 k]

private theorem initial_heads :
    ∀ t : Fin 2,
      0 < historyWidth t.val ∧ historyWidth t.val ≤ 6 ∧
      0 < historyDigits t.val (historyWidth t.val - 1) ∧
      value (historyDigits t.val) (historyWidth t.val) = orbit 99407 t.val := by
  decide +kernel

private theorem initial_digits :
    ∀ t : Fin 2, ∀ i : Fin 6, historyDigits t.val i.val ≤ 9 := by
  decide +kernel

private theorem initial_canonical (t : Fin 2) :
    Canonical (orbit 99407 t.val) (historyDigits t.val) (historyWidth t.val) := by
  have hh := initial_heads t
  refine ⟨hh.1, ?_, hh.2.2.1, hh.2.2.2⟩
  intro i hi
  exact initial_digits t ⟨i, Nat.lt_of_lt_of_le hi hh.2.1⟩

/-- Canonical rows for the SAME nine-state numeric trajectory. Only the
two new boundary rows are recomputed; the seven later rows reuse the tail. -/
theorem canonical_history (t : Nat) (ht : t < 9) :
    Canonical (orbit 99407 t) (historyDigits t) (historyWidth t) := by
  cases t with
  | zero => exact initial_canonical ⟨0, by decide⟩
  | succ t =>
      cases t with
      | zero => exact initial_canonical ⟨1, by decide⟩
      | succ k =>
          change Canonical (orbit 99407 (k + 2))
            (digits 1 (k + 1)) (width 1 (k + 1))
          rw [tail_alignment]
          exact canonical_trajectories ⟨1, by decide⟩ (k + 1) (by omega)

private theorem actual_clock (t : Nat) (ht : t < 8) :
    carry (columnSum (historyDigits t) (historyWidth t)) (historyWidth t) =
      (if t = 0 ∨ t = 2 ∨ t = 4 then 1 else 0) := by
  cases t with
  | zero => decide +kernel
  | succ t =>
      cases t with
      | zero => decide +kernel
      | succ k =>
          change carry (columnSum (digits 1 (k + 1)) (width 1 (k + 1)))
            (width 1 (k + 1)) =
            (if k + 2 = 0 ∨ k + 2 = 2 ∨ k + 2 = 4 then 1 else 0)
          have hh := actual_clocks ⟨1, by decide⟩ ⟨k + 1, by omega⟩
          rw [hh]
          have he : (k + 1 = 1 ∨ k + 1 = 3) ↔
              (k + 2 = 0 ∨ k + 2 = 2 ∨ k + 2 = 4) := by omega
          by_cases h : k + 1 = 1 ∨ k + 1 = 3
          · rw [if_pos h, if_pos (he.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (he.mpr h'))]

private theorem target_prefix :
    Prefix (columnSum (historyDigits 4) (historyWidth 4))
      (historyWidth 4) 11 9 5 :=
  target_prefixes ⟨1, by decide⟩

private theorem finite_residues :
    ∀ t : Fin 9,
      11 ∣ orbit 99407 t.val ∧ orbit 99407 t.val % 3 ≠ 0 := by
  decide +kernel

/-- The first palindrome occurs exactly at time8. The proof transports the
existing first-hit result and checks only the two new earlier states. -/
theorem first_hit_eight :
    Palindrome (orbit 99407 8) ∧
    ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 99407 t) := by
  constructor
  · change Palindrome (orbit 99407 (6 + 2))
    rw [tail_alignment]
    exact (first_hit_seven ⟨1, by decide⟩).1
  · intro t ht
    cases t with
    | zero => decide +kernel
    | succ t =>
        cases t with
        | zero => decide +kernel
        | succ k =>
            change ¬ Palindrome (orbit 99407 (k + 2))
            rw [tail_alignment]
            exact (first_hit_seven ⟨1, by decide⟩).2 (k + 1) (by omega)

/-- The mixed010 prefix branch remains realizable when its starting state
U=169906 is itself a genuine positive successor. Every supplied row is
divisible by11 and nonzero modulo3. No original196 membership is asserted. -/
theorem realized_with_earlier_predecessor :
    ∃ (n : Nat) (d : Nat → Nat → Nat) (W : Nat → Nat),
      n = 99407 ∧ 0 < n ∧ orbit n 1 = 169906 ∧
      (∀ t : Nat, t < 9 → Canonical (orbit n t) (d t) (W t)) ∧
      (∀ t : Fin 9, 11 ∣ orbit n t.val ∧ orbit n t.val % 3 ≠ 0) ∧
      (∀ t : Fin 8,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 0 ∨ t.val = 2 ∨ t.val = 4 then 1 else 0)) ∧
      Prefix (columnSum (d 4) (W 4)) (W 4) 11 9 5 ∧
      Palindrome (orbit n 8) ∧
      (∀ t : Nat, t < 8 → ¬ Palindrome (orbit n t)) := by
  refine ⟨99407, historyDigits, historyWidth, rfl, by decide,
    by decide +kernel, canonical_history, finite_residues, ?_, target_prefix,
    first_hit_eight.1, first_hit_eight.2⟩
  intro t
  exact actual_clock t.val t.isLt

/-- The entire new orbit matches the modulo99 phase of the196 orbit
shifted by three steps. This is residue equality, not integer-orbit equality. -/
theorem all_time_mod99_shadow (t : Nat) :
    orbit 99407 t % 99 = orbit 196 (t + 3) % 99 := by
  have hbase : orbit 196 3 = 7436 := by decide +kernel
  have hshift : orbit 196 (t + 3) = orbit 7436 t := by
    calc
      orbit 196 (t + 3) = orbit (orbit 196 3) t := by
        rw [Nat.add_comm t 3, LychrelCertificates.orbit_add]
      _ = orbit 7436 t := by rw [hbase]
  have hres : 99407 % 99 = 7436 % 99 := by decide
  rw [hshift]
  calc
    orbit 99407 t % 99 = (2 ^ t * 99407) % 99 :=
      Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 99407 t (by decide)
    _ = (2 ^ t * 7436) % 99 := by
      simp only [Nat.mul_mod, Nat.mod_mod, hres]
    _ = orbit 7436 t % 99 :=
      (Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 7436 t (by decide)).symm

#print axioms tail_alignment
#print axioms canonical_history
#print axioms first_hit_eight
#print axioms realized_with_earlier_predecessor
#print axioms all_time_mod99_shadow
end P196.Actual196NongrowthAdjacency.OuterElevenMixedNineEarlierWitness
