import P196.Periodic.Centres.CentreEndpointDensity.Prefix
import P196.Periodic.Centres.CentreEndpointDensity.Phases
import P196.Boundaries.TemporalStrips.WholeWordLift.ActualWordStrip

/-! Strict half-density for actual endpoint cycles with central digits 3 and 6. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.WholeWord

/-- No literal endpoint cycle with central 3/6 can attain half-density.
The contradiction is obtained from a finite strip of the actual digit orbit. -/
theorem saturated36_impossible (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s)
    (hd : (s 0).digit = 3 ∨ (s 0).digit = 6)
    (hsat : 2 * growth K p s p = p) : False := by
  obtain ⟨_, k, _, hclock⟩ := saturated_shifted_clock K p s hK hc hsat
  obtain ⟨d, hd, hph⟩ := cycle36_phase_pairs K p s hc hd k
  let sr := fun i => phase p s (k + i)
  have hcr : Cycle K p sr := rotate_cycle K p s k hc
  let q := initialColumns K (sr 0) 3
  let L := width K 3
  let W := K + 1
  have ha : Admissible L q := NormalizationBridge.canonical_admissible
    (number K (sr 0) 3) (word K (sr 0) 3) L
    (word_canonical K (sr 0) 3 hK (hcr.2 0 hcr.1).1)
  have hW : 0 < W := by dsimp [W]; omega
  have hWL : W < L := by dsimp [W, L, width]; omega
  have hcut : ∀ t,
      (iterPairs q L t).2 (W - 1) = 2 * (phase p s (k + t)).digit ∧
      (iterPairs q L t).2 W = 2 * (phase p s (k + t)).digit := by
    intro t
    have hh := iterated_columns K p sr 3 t hK hcr
    have hr : phase p sr t = phase p s (k + t) := rotated_phase p s k t
    have hzero : W - 1 = K := by dsimp [W]
    change (iterPairs (initialColumns K (sr 0) 3) (width K 3) t).2 (W - 1) = _ ∧
      (iterPairs (initialColumns K (sr 0) 3) (width K 3) t).2 W = _
    rw [hzero, hh.2 K (by unfold width; omega), hh.2 W (by dsimp [W, width]; omega)]
    rw [word_middle_column K _ _ K (by omega) (by omega),
      word_middle_column K _ _ W (by dsimp [W]; omega) (by dsimp [W]; omega), hr]
    exact ⟨rfl, rfl⟩
  have htime : ∀ t, carry (iterPairs q L t).2 (iterPairs q L t).1 = t % 2 := by
    intro t
    have hh := iterated_clock K p sr 3 t hK hcr
    have hr : phase p sr t = phase p s (k + t) := rotated_phase p s k t
    rw [hr, hclock t] at hh
    exact hh
  have hAlt : P196.Agent4.TemporalStrip.ActualWord.Alternates q L (2 * W) := by
    intro j hj
    change carry (iterPairs q L (2 * j)).2 (iterPairs q L (2 * j)).1 = 0 ∧
      carry (iterPairs q L (2 * j + 1)).2 (iterPairs q L (2 * j + 1)).1 = 1
    rw [htime, htime]
    omega
  have hBand : P196.Agent4.TemporalStrip.ActualWord.Band q L W (2 * W) 6 12 ∨
      P196.Agent4.TemporalStrip.ActualWord.Band q L W (2 * W) 12 6 := by
    rcases hd with rfl | rfl
    · left
      intro j hj
      have he := hcut (2 * j)
      have ho := hcut (2 * j + 1)
      have hp := hph j
      exact ⟨he.1.trans hp.1, he.2.trans hp.1,
        ho.1.trans hp.2, ho.2.trans hp.2⟩
    · right
      intro j hj
      have he := hcut (2 * j)
      have ho := hcut (2 * j + 1)
      have hp := hph j
      exact ⟨he.1.trans hp.1, he.2.trans hp.1,
        ho.1.trans hp.2, ho.2.trans hp.2⟩
  have hb := P196.Agent4.TemporalStrip.ActualWord.actual_band_duration_bound q L W (2 * W)
    ha hW hWL hAlt hBand
  omega

theorem cycle36_strict_density (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s)
    (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) : 2 * growth K p s p < p := by
  have hb := (cycle_width_budget K p s hK hc).1
  have hn : 2 * growth K p s p ≠ p := fun he => saturated36_impossible K p s hK hc hd he
  omega

theorem cycle36_integral_density (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s)
    (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) : 2 * (growth K p s p + 1) ≤ p := by
  have hs := cycle36_strict_density K p s hK hc hd
  have he := cycle36_period_even K p s hc hd
  omega

end CentreEndpointDensity
