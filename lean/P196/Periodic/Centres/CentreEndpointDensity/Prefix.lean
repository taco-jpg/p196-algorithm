import P196.Periodic.Centres.CentreEndpointDensity.Actual
import P196.Bands.SaturatedEightCycle.SaturatedProfile

/-! A saturated literal endpoint cycle forces the computed alternating clock. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.WholeWord P196.Agent4.Saturation

/-- Three protected columns include short endpoint blocks K=1 and K=2.
Only a run of length at least three is used for this projection. -/
theorem iterated_prefix (K p : Nat) (s : Nat → State) (k t : Nat)
    (hK : 1 ≤ K) (hc : Cycle K p s) (hk : 3 ≤ k) :
    prefix3 (iterPairs (initialColumns K (s 0) k) (width K k) t).2 =
      prefix3 (endpointColumn K (phase p s t)) := by
  have hh := iterated_columns K p s k t hK hc
  unfold prefix3
  rw [hh.2 0 (by unfold width; omega), hh.2 1 (by unfold width; omega),
    hh.2 2 (by unfold width; omega)]
  rw [word_endpoint_column K _ _ 0 (by omega),
    word_endpoint_column K _ _ 1 (by omega),
    word_endpoint_column K _ _ 2 (by omega)]

theorem saturated_clock_profile (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (hsat : 2 * growth K p s p = p) :
    p % 8 = 0 ∧ ∃ r : Fin 8, ∀ t, gain K (phase p s t) = (r.val + t) % 2 := by
  let q := initialColumns K (s 0) 3
  let L := width K 3
  have ha : Admissible L q := NormalizationBridge.canonical_admissible
    (number K (s 0) 3) (word K (s 0) 3) L
    (word_canonical K (s 0) 3 hK (hc.2 0 hc.1).1)
  have hL : 3 ≤ L := by dsimp [L, width]; omega
  have hreturn : prefix3 (iterPairs q L p).2 = prefix3 q := by
    have hf := iterated_prefix K p s 3 p hK hc (by decide)
    have hz := iterated_prefix K p s 3 0 hK hc (by decide)
    rw [phase_period] at hf
    rw [phase_zero] at hz
    exact hf.trans hz.symm
  have hwidth : 2 * (iterPairs q L p).1 = 2 * L + p := by
    have hw := (iterated_columns K p s 3 p hK hc).1
    dsimp [q, L]
    rw [hw]
    unfold width
    omega
  have h8 := actual_saturated_prefix_return q L p ha hL hreturn hwidth
  obtain ⟨r, hr, _⟩ := Agent2.SaturatedProfile.actualSaturatedEightCycleTarget
    q L p ha hL hreturn hwidth
  have hclock : ∀ i, i < p → gain K (phase p s i) = (r.val + i) % 2 := by
    intro i hi
    have had := CarryHistory.iterPairs_admissible q L i ha
    have he : carry (iterPairs q L i).2 ((iterPairs q L i).1 - 3) ≤ 1 :=
      carry_bounded _ _ had.2.2.1 _ (by omega)
    have hh := congrArg Prod.snd (iterPairs_prefix_evolution q L i ha hL)
    rw [hr i hi, Agent2.SaturatedProfile.cycle_overflow _ _ he] at hh
    exact (iterated_clock K p s 3 i hK hc).symm.trans hh.symm
  refine ⟨h8, r, ?_⟩
  intro t
  have hh := hclock (t % p) (Nat.mod_lt _ hc.1)
  have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have hm := Nat.mod_mod_of_dvd t h2
  have hp : phase p s (t % p) = phase p s t := by simp [phase]
  rw [hp] at hh
  omega

theorem saturated_shifted_clock (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (hsat : 2 * growth K p s p = p) :
    p % 8 = 0 ∧ ∃ k, k ≤ 1 ∧ ∀ t, gain K (phase p s (k + t)) = t % 2 := by
  obtain ⟨h8, r, hr⟩ := saturated_clock_profile K p s hK hc hsat
  refine ⟨h8, r.val % 2, by omega, ?_⟩
  intro t
  have hh := hr (r.val % 2 + t)
  omega

end CentreEndpointDensity
