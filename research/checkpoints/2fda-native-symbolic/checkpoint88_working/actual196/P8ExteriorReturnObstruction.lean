import P196.P8ReturnReachability.Charge

/-!
# Genuine exterior returns without a complete fixed-centre regeneration

For every requested number of eight-phase laps there is one positive ordinary
decimal seed with an exact protected trajectory through all those laps.
The initial centre is the symmetric bounded word [0]. Every seed in that
fixed-centre family has alternating value 4 modulo11, whereas every positive ordinary orbit is
divisible by11 after six steps. Hence no late iterate returns numerically
to any member of the initial fixed-centre family, even with another reserve.

This is a counterexample to inferring a complete same-centre return from a
finite protected exterior recurrence. It is not an actual196 entry, a
palindrome witness, or a counterexample to a seed-specific196 theorem.
The whole coefficient words are symmetric. The known mod11 filter excludes
these seeds from the late actual196 orbit; that limitation is explicit below.
The existing charge identity and return equivalences are reused, not reproved.
Each displayed trajectory uses one fixed seed, and its intermediate digits
are the actual decimal digits. All its displayed states are nonpalindromic.

SOURCE ONLY: independently unreviewed and strict pending.
No new computation or accepted proof rebuilding is claimed.
-/

namespace P8ExteriorReturnObstruction

open Agent120.Neutral LatticeBand P8UniversalPump Agent2Exterior

set_option autoImplicit false
set_option Elab.async false

def centre : List Nat := [0]

def seed (q : Nat) : Nat := val 10 (template 0 q centre)

private theorem centre_bounded : ∀ v ∈ centre, v ≤ 18 := by
  intro v hv
  simp [centre] at hv
  omega

/-- The existing odd-centre charge identity supplies a uniform obstruction. -/
theorem seed_alternating_residue (q : Nat) :
    ((seed q : Nat) : Int) % 11 = 4 := by
  change (val 10 (template 0 q centre) : Int) % 11 = 4
  rw [RootedAllPhaseMod11.value_alternating_mod11,
    P8ReturnReachability.template_odd_charge q centre (by decide)]
  simp only [centre, alternatingSum]
  omega

private theorem seed_not_dvd11 (q : Nat) : ¬ 11 ∣ seed q := by
  rintro ⟨k, hk⟩
  have h := seed_alternating_residue q
  rw [hk] at h
  change (11 * (k : Int)) % 11 = 4 at h
  omega

private theorem seed_positive (q : Nat) : 0 < seed q :=
  template_positive 0 q centre centre_bounded

/-- No late ordinary iterate reaches any seed with the original centre,
at any reserve. This is stronger than failure of one proposed return time. -/
theorem no_late_fixed_centre_return (q r T : Nat) (hT : 6 ≤ T) :
    Lychrel196.orbit (seed q) T ≠ seed r := by
  intro heq
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le
    (seed q) T (seed_positive q) hT
  rw [heq] at hz
  exact seed_not_dvd11 r (Nat.dvd_of_mod_eq_zero hz)

/-- The counterexample family is not a late actual196 entry. -/
theorem no_late_actual196_entry (q k : Nat) (hk : 6 ≤ k) :
    Lychrel196.orbit 196 k ≠ seed q := by
  intro heq
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 k (by decide) hk
  rw [heq] at hz
  exact seed_not_dvd11 q (Nat.dvd_of_mod_eq_zero hz)

private theorem actual_trace_value (T q i : Nat) (hi : i ≤ T) :
    Lychrel196.orbit (seed (T + q + 1)) i =
      val 10 (template (phaseIter 0 i) (T + q + 1 - i)
        (coreIter 0 centre i)) := by
  have h := wordIter_template 0 centre centre_bounded i (T + q + 1 - i)
  have hsize : i + (T + q + 1 - i) = T + q + 1 := by omega
  rw [hsize] at h
  rw [PaperX07Predecessors.decimal_orbit_eq, seed, orbit_wordIter, h]

private theorem actual_trace_digits (T q i : Nat) (hi : i ≤ T) :
    digits 10 (Lychrel196.orbit (seed (T + q + 1)) i) =
      lowCap (phaseIter 0 i) ++
      rp (lowTile (phaseIter 0 i)) (T + q - i) ++
      coreDigits (phaseIter 0 i) (coreIter 0 centre i) ++
      rp (alignedHighTile (phaseIter 0 i)) (T + q - i) ++
      alignedHighCap (phaseIter 0 i) := by
  rw [actual_trace_value T q i hi]
  have hremain : T + q + 1 - i = (T + q - i) + 1 := by omega
  rw [hremain]
  exact actual_digits (phaseIter 0 i) (T + q - i) (coreIter 0 centre i)
    (coreIter_bounded 0 centre centre_bounded i)

private theorem actual_trace_safe (T q i : Nat) (hi : i ≤ T) :
    ¬ IsPal 10 (Lychrel196.orbit (seed (T + q + 1)) i) := by
  rw [actual_trace_value T q i hi]
  have hremain : T + q + 1 - i = (T + q - i) + 1 := by omega
  rw [hremain]
  exact template_safe (phaseIter 0 i) (T + q - i) (coreIter 0 centre i)
    (coreIter_bounded 0 centre centre_bounded i)

/-- Every finite number of eight-phase laps is realized by one genuine
ordinary trajectory. All intermediate whole values and digits are supplied;
the returned centre is the actual coreIter result, not the original centre.

The same seed cannot return to the original fixed-centre family at any time
at least six. Increasing the reserve therefore supplies longer protected
histories without supplying a regenerative fixed-centre return. -/
theorem arbitrary_laps_without_fixed_centre_regeneration
    (m q : Nat) (hm : 0 < m) :
    let n := seed (8 * m + q + 1)
    0 < n ∧
    (∀ i, i ≤ 8 * m →
      (∀ v ∈ coreIter 0 centre i, v ≤ 18) ∧
      Lychrel196.orbit n i =
        val 10 (template (phaseIter 0 i) (8 * m + q + 1 - i)
          (coreIter 0 centre i)) ∧
      digits 10 (Lychrel196.orbit n i) =
        lowCap (phaseIter 0 i) ++
        rp (lowTile (phaseIter 0 i)) (8 * m + q - i) ++
        coreDigits (phaseIter 0 i) (coreIter 0 centre i) ++
        rp (alignedHighTile (phaseIter 0 i)) (8 * m + q - i) ++
        alignedHighCap (phaseIter 0 i) ∧
      ¬ IsPal 10 (Lychrel196.orbit n i)) ∧
    Lychrel196.orbit n (8 * m) =
      val 10 (template 0 (q + 1) (coreIter 0 centre (8 * m))) ∧
    coreIter 0 centre (8 * m) ≠ centre ∧
    (∀ r T, 6 ≤ T → Lychrel196.orbit n T ≠ seed r) := by
  dsimp only
  have hphase : phaseIter 0 (8 * m) = 0 :=
    phaseIter_period 0 (8 * m) ⟨m, rfl⟩
  have hremain : 8 * m + q + 1 - 8 * m = q + 1 := by omega
  have hend :
      Lychrel196.orbit (seed (8 * m + q + 1)) (8 * m) =
        val 10 (template 0 (q + 1) (coreIter 0 centre (8 * m))) := by
    have h := actual_trace_value (8 * m) q (8 * m) (Nat.le_refl _)
    simpa only [hphase, hremain] using h
  refine ⟨seed_positive _, ?_, hend, ?_, ?_⟩
  · intro i hi
    exact ⟨coreIter_bounded 0 centre centre_bounded i,
      actual_trace_value (8 * m) q i hi, actual_trace_digits (8 * m) q i hi,
      actual_trace_safe (8 * m) q i hi⟩
  · intro hcore
    have heq : Lychrel196.orbit (seed (8 * m + q + 1)) (8 * m) =
        seed (q + 1) := by
      simpa only [hcore, seed] using hend
    exact no_late_fixed_centre_return (8 * m + q + 1) (q + 1)
      (8 * m) (by omega) heq
  · intro r T hT
    exact no_late_fixed_centre_return (8 * m + q + 1) r T hT

#print axioms seed_alternating_residue
#print axioms no_late_fixed_centre_return
#print axioms no_late_actual196_entry
#print axioms arbitrary_laps_without_fixed_centre_regeneration

end P8ExteriorReturnObstruction
