import P196.P8UniversalPump.Iteration
import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates
import P196.Orbit196ModularResidues.Orbit196Mod3
import P196.EightPalindromeFamilyExclusions.TemporalResidues

/-! Exact raw-return consequences of the fixed-template mass argument
credited to Agent14ChargeSaturation and CERT_SPEC_Q01. Existing ordinary
semantics and 196 residue invariants are reused. No return is supplied. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def seed (q : Nat) (C : List Nat) : Nat :=
  val 10 (template 0 q C)

theorem template_mass (q : Nat) (C : List Nat) :
    (template 0 q C).sum = 772 + 360 * q + C.sum := by
  have hB : (cap (0 : Fin 8)).sum = 386 := by decide +kernel
  have hW : (tile (0 : Fin 8)).sum = 180 := by decide +kernel
  have hR : (rp (tile (0 : Fin 8)) q).sum = 180 * q := by
    simpa only [PaperMod11.copies, hW] using
      PaperLength.sum_copies (tile (0 : Fin 8)) q
  have hRR : (rp (tile (0 : Fin 8)).reverse q).sum = 180 * q := by
    simpa only [PaperMod11.copies, Agent2Exterior.sum_reverse, hW] using
      PaperLength.sum_copies (tile (0 : Fin 8)).reverse q
  simp only [template, Agent2Exterior.sum_append,
    Agent2Exterior.sum_reverse, hB, hR, hRR]
  omega

theorem seed_mod9 (q : Nat) (C : List Nat) :
    seed q C % 9 = (7 + C.sum) % 9 := by
  unfold seed
  rw [PaperLength.val_mod9, template_mass]
  omega

theorem raw_return_mod9 (T q e : Nat) (C : List Nat)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C) :
    orbit 10 (seed q C) T % 9 = seed q C % 9 := by
  calc
    orbit 10 (seed q C) T % 9 =
        val 10 (wordIter T (template 0 q C)) % 9 := by
      rw [seed, P8UniversalPump.orbit_wordIter]
    _ = val 10 (template 0 (q + e) C) % 9 :=
      congrArg (fun P : List Nat => val 10 P % 9) hret
    _ = seed q C % 9 := by
      change seed (q + e) C % 9 = seed q C % 9
      rw [seed_mod9, seed_mod9]

/-- No bounds, symmetry or reserve hypothesis is needed. -/
theorem raw_return_dvd3_of_time_nonzero (T q e : Nat) (C : List Nat)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hT : T % 6 ≠ 0) :
    3 ∣ seed q C := by
  let n := seed q C
  have hfix : orbit 10 n T % 9 = n % 9 :=
    raw_return_mod9 T q e C hret
  have hperiod (j : Nat) :
      orbit 10 n (j + 6) % 9 = orbit 10 n j % 9 := by
    rw [Agent120.Neutral.orbit_add]
    exact PaperLength.six_steps_mod9 _
  have hreduce :=
    Agent423.TemporalResidues.periodic_reduce
      (fun j : Nat => orbit 10 n j % 9) 6 (by decide) hperiod T
  have hsmall : orbit 10 n (T % 6) % 9 = n % 9 :=
    hreduce.symm.trans hfix
  have hs (j : Nat) :
      orbit 10 n (j + 1) % 9 = (2 * orbit 10 n j) % 9 :=
    PaperLength.step_mod9 _
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4
  change orbit 10 n 1 % 9 = (2 * n) % 9 at h0
  have hlt : T % 6 < 6 := Nat.mod_lt _ (by decide)
  have hcases :
      T % 6 = 1 ∨ T % 6 = 2 ∨ T % 6 = 3 ∨
      T % 6 = 4 ∨ T % 6 = 5 := by omega
  have hn : n % 3 = 0 := by
    rcases hcases with h | h | h | h | h
    all_goals
      rw [h] at hsmall
      omega
  exact Nat.dvd_of_mod_eq_zero hn

theorem raw_return_dvd3_of_time_two_or_four
    (T q e : Nat) (C : List Nat)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hT : T % 6 = 2 ∨ T % 6 = 4) :
    3 ∣ seed q C :=
  raw_return_dvd3_of_time_nonzero T q e C hret (by omega)

theorem raw_return_time_divisible_six
    (T q e : Nat) (C : List Nat)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hn : ¬ 3 ∣ seed q C) :
    6 ∣ T := by
  by_cases hT : T % 6 = 0
  · exact Nat.dvd_of_mod_eq_zero hT
  · exact False.elim
      (hn (raw_return_dvd3_of_time_nonzero T q e C hret hT))

theorem raw_return_orbits_disjoint196
    (T q e : Nat) (C : List Nat)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hT : T % 6 ≠ 0) (n t : Nat) :
    Lychrel196.orbit (seed q C) n ≠ Lychrel196.orbit 196 t := by
  have hd : 3 ∣ Lychrel196.orbit (seed q C) n :=
    Agent423.TemporalResidues.orbit_preserves_divisor99
      3 (seed q C) n (by decide)
      (raw_return_dvd3_of_time_nonzero T q e C hret hT)
  intro he
  rw [he] at hd
  exact Agent315.TemporalColumn99.not_dvd3_orbit196 t hd

theorem raw_return160_dvd3 (q e : Nat) (C : List Nat)
    (hret : wordIter 160 (template 0 q C) = template 0 (q + e) C) :
    3 ∣ seed q C :=
  raw_return_dvd3_of_time_nonzero 160 q e C hret (by decide)

theorem raw_return160_centre_mod3 (q e : Nat) (C : List Nat)
    (hret : wordIter 160 (template 0 q C) = template 0 (q + e) C) :
    C.sum % 3 = 2 := by
  have hd := raw_return160_dvd3 q e C hret
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hm := seed_mod9 q C
  omega

theorem raw_return160_orbits_disjoint196
    (q e : Nat) (C : List Nat)
    (hret : wordIter 160 (template 0 q C) = template 0 (q + e) C)
    (n t : Nat) :
    Lychrel196.orbit (seed q C) n ≠ Lychrel196.orbit 196 t :=
  raw_return_orbits_disjoint196 160 q e C hret (by decide) n t

#print axioms template_mass
#print axioms seed_mod9
#print axioms raw_return_mod9
#print axioms raw_return_dvd3_of_time_nonzero
#print axioms raw_return_dvd3_of_time_two_or_four
#print axioms raw_return_time_divisible_six
#print axioms raw_return_orbits_disjoint196
#print axioms raw_return160_dvd3
#print axioms raw_return160_centre_mod3
#print axioms raw_return160_orbits_disjoint196
end P8ReturnReachability
