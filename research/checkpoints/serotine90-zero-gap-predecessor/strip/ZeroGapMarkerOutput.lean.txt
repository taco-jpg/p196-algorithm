import P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker

/-!
Actual successor strip at the first low interior marker of an admissible
source with prefix (9,9,10,9).

The carry ports belong to the supplied complete source. The physical
successor retains the neutral collar and raises its first low marker by
ten. Existing neutral-block and actual-interval APIs are reused.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Actual carry ports and physical output at the supplied first marker. -/
theorem first_marker_output_strip
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hjlo : 4 ≤ j) (hjhi : j < L-4)
    (hsmall : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    (∀ i, 4 ≤ i → i ≤ j →
      carry q i = 1 ∧ carry q (L-i) = 0) ∧
    (∀ i, 4 ≤ i → i < j → nextColumns q L i = 9) ∧
    nextColumns q L j = q j + 10 := by
  have hc4 : carry q 4 = 1 := by
    simp [carry, h0, h1, h2, h3]
  have hb := carry_bounded q L ha.2.2.1 (L-1-j) (by omega)
  have ht :=
    (folded_carry_transition q L j (by omega) ha.2.2.2.1).2
  have hreset : carry q (L-j) = 0 := by omega
  have hlow : ∀ i, 4 ≤ i → i ≤ j → carry q i = 1 := by
    intro i hilo hihi
    have hn :=
      IncomingCarry.carryIn_nines
        (fun k => q (4+k)) (carry q 4) (i-4) (by omega)
        (fun k hk => hpre (4+k) (by omega) (by omega))
    rw [IncomingCarry.carryIn_actual_interval q 4 (i-4)] at hn
    rw [show 4+(i-4) = i by omega, hc4] at hn
    exact hn
  have hhigh : ∀ i, 4 ≤ i → i ≤ j → carry q (L-i) = 0 := by
    intro i hilo hihi
    have hneutral : ∀ k, k < j-i → q ((L-j)+k) = 9 := by
      intro k hk
      rw [ha.2.2.2.1 ((L-j)+k) (by omega)]
      exact hpre (L-1-((L-j)+k)) (by omega) (by omega)
    have hn :=
      IncomingCarry.carryIn_nines
        (fun k => q ((L-j)+k)) (carry q (L-j)) (j-i)
        (by omega) hneutral
    rw [IncomingCarry.carryIn_actual_interval q (L-j) (j-i)] at hn
    rw [show (L-j)+(j-i) = L-i by omega, hreset] at hn
    exact hn
  have hdelay : ∀ i, 4 ≤ i → i ≤ j →
      extended q L (L-i) = 9 := by
    intro i hilo hihi
    have hp : q (i-1) = 9 := by
      by_cases hi4 : i = 4
      · simpa only [hi4] using h3
      · exact hpre (i-1) (by omega) (by omega)
    have hd := folded_delay_update q L (i-1) (by omega) ha.2.2.2.1
    rw [show i-1+1 = i by omega,
      show L-1-(i-1) = L-i by omega] at hd
    have hc := hhigh i hilo hihi
    simpa [hp, hc] using hd
  have hg :=
    (ZeroGapCarryCompletion.source_prefix_output
      q L ha (by omega) h0 h1 h2 h3).1
  have hformula : ∀ i, 4 ≤ i → i ≤ j →
      nextColumns q L i = 9 + (q i + 1) % 10 := by
    intro i hilo hihi
    have he := folded_emission_overflow q L i (by omega) hg
    rw [hlow i hilo hihi, hdelay i hilo hihi] at he
    omega
  refine ⟨fun i hilo hihi => ⟨hlow i hilo hihi, hhigh i hilo hihi⟩, ?_, ?_⟩
  · intro i hilo hihi
    have he := hformula i hilo (by omega)
    simpa [hpre i hilo hihi] using he
  · have he := hformula j hjlo (Nat.le_refl j)
    omega

/-- A long zero-gap source exposes its same first low marker as the
first high successor coefficient after the unchanged neutral collar. -/
theorem long_zero_gap_has_first_high_output
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 8 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hzero : 4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 0 ∧ nextColumns q L 3 = 0) :
    ∃ j, 4 ≤ j ∧ j < L-4 ∧ q j ≤ 8 ∧
      (∀ i, 4 ≤ i → i < j → q i = 9) ∧
      (∀ i, 4 ≤ i → i ≤ j →
        carry q i = 1 ∧ carry q (L-i) = 0) ∧
      (∀ i, 4 ≤ i → i < j → nextColumns q L i = 9) ∧
      nextColumns q L j = q j + 10 ∧
      10 ≤ nextColumns q L j ∧ nextColumns q L j ≤ 18 := by
  obtain ⟨j, hjlo, hjhi, hsmall, hpre⟩ :=
    (ZeroGapInteriorMarker.long_zero_gap_iff_marker
      q L ha hL h0 h1 h2 h3).mp hzero
  obtain ⟨hports, hstrip, hout⟩ :=
    first_marker_output_strip q L j ha h0 h1 h2 h3
      hjlo hjhi hsmall hpre
  exact ⟨j, hjlo, hjhi, hsmall, hpre, hports, hstrip, hout,
    by omega, by omega⟩

#print axioms first_marker_output_strip
#print axioms long_zero_gap_has_first_high_output

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput
