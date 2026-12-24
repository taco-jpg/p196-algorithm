import P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput

/-!
Forward second growth at the inherited first marker.

Every width and carry port belongs to the supplied complete word.
The two-step result uses two actual successor computations and preserves
both sources' carry ports. Neutral propagation uses the existing block APIs.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A first high marker after index four forces the next growth and its
exact physical successor prefix, neutral strip, and lowered marker. -/
theorem high_marker_output_strip
    (g : Nat → Nat) (W j : Nat)
    (ha : Admissible W g)
    (h0 : g 0 = 10) (h1 : g 1 = 9)
    (h2 : g 2 = 0) (h3 : g 3 = 0)
    (hjlo : 5 ≤ j) (hjhi : j < W)
    (hpre : ∀ i, 4 ≤ i → i < j → g i = 9)
    (hmarkerlo : 10 ≤ g j) (hmarkerhi : g j ≤ 18) :
    carry g W = 1 ∧ nextWidth g W = W+1 ∧
    (∀ i, 4 ≤ i → i ≤ j →
      carry g i = 0 ∧ carry g (W-i) = 1) ∧
    nextColumns g W 0 = 1 ∧ nextColumns g W 1 = 0 ∧
    nextColumns g W 2 = 10 ∧ nextColumns g W 3 = 0 ∧
    nextColumns g W 4 = 10 ∧
    (∀ i, 5 ≤ i → i < j → nextColumns g W i = 9) ∧
    nextColumns g W j = g j - 10 := by
  have hc1 : carry g 1 = 1 := by simp [carry, h0]
  have hc2 : carry g 2 = 1 := by simp [carry, h0, h1]
  have hc3 : carry g 3 = 0 := by simp [carry, h0, h1, h2]
  have hc4 : carry g 4 = 0 := by simp [carry, h0, h1, h2, h3]
  have h4 : g 4 = 9 := hpre 4 (by omega) (by omega)
  have hb := carry_bounded g W ha.2.2.1 (W-1-j) (by omega)
  have htj :=
    (folded_carry_transition g W j hjhi ha.2.2.2.1).2
  have hreset : carry g (W-j) = 1 := by omega
  have hlow : ∀ i, 4 ≤ i → i ≤ j → carry g i = 0 := by
    intro i hilo hihi
    have hn :=
      IncomingCarry.carryIn_nines
        (fun k => g (4+k)) (carry g 4) (i-4) (by omega)
        (fun k hk => hpre (4+k) (by omega) (by omega))
    rw [IncomingCarry.carryIn_actual_interval g 4 (i-4)] at hn
    rw [show 4+(i-4) = i by omega, hc4] at hn
    exact hn
  have hhigh : ∀ i, 4 ≤ i → i ≤ j → carry g (W-i) = 1 := by
    intro i hilo hihi
    have hneutral : ∀ k, k < j-i → g ((W-j)+k) = 9 := by
      intro k hk
      rw [ha.2.2.2.1 ((W-j)+k) (by omega)]
      exact hpre (W-1-((W-j)+k)) (by omega) (by omega)
    have hn :=
      IncomingCarry.carryIn_nines
        (fun k => g ((W-j)+k)) (carry g (W-j)) (j-i)
        (by omega) hneutral
    rw [IncomingCarry.carryIn_actual_interval g (W-j) (j-i)] at hn
    rw [show (W-j)+(j-i) = W-i by omega, hreset] at hn
    exact hn
  have hb4 : carry g (W-4) = 1 := hhigh 4 (by omega) (by omega)
  have ht0 := (folded_carry_transition g W 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition g W 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition g W 2 (by omega) ha.2.2.2.1).2
  have ht3 := (folded_carry_transition g W 3 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [show W-1-1 = W-2 by omega] at ht1
  rw [show W-1-2 = W-3 by omega] at ht2
  rw [show W-1-3 = W-4 by omega] at ht3
  have hb3 : carry g (W-3) = 0 := by omega
  have hb2 : carry g (W-2) = 0 := by omega
  have hb1 : carry g (W-1) = 0 := by omega
  have hg : carry g W = 1 := by omega
  have hw : nextWidth g W = W+1 := by simp [nextWidth, hg]
  have hd0 := folded_delay_update g W 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update g W 1 (by omega) ha.2.2.2.1
  have hd2 := folded_delay_update g W 2 (by omega) ha.2.2.2.1
  have hd3 := folded_delay_update g W 3 (by omega) ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero] at hd0
  rw [show W-1-1 = W-2 by omega] at hd1
  rw [show W-1-2 = W-3 by omega] at hd2
  rw [show W-1-3 = W-4 by omega] at hd3
  change extended g W (W-1) = (g 0 + carry g (W-1)) % 10 at hd0
  change extended g W (W-2) = (g 1 + carry g (W-2)) % 10 at hd1
  change extended g W (W-3) = (g 2 + carry g (W-3)) % 10 at hd2
  change extended g W (W-4) = (g 3 + carry g (W-4)) % 10 at hd3
  have hprefix :
      nextColumns g W 0 = 1 ∧ nextColumns g W 1 = 0 ∧
      nextColumns g W 2 = 10 ∧ nextColumns g W 3 = 0 ∧
      nextColumns g W 4 = 10 := by
    have he0 := next_column_overflow_outer g W ha.1 hg
    have he1 := folded_emission_overflow g W 1 (by omega) hg
    have he2 := folded_emission_overflow g W 2 (by omega) hg
    have he3 := folded_emission_overflow g W 3 (by omega) hg
    have he4 := folded_emission_overflow g W 4 (by omega) hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hdelay : ∀ i, 5 ≤ i → i ≤ j →
      extended g W (W-i) = 0 := by
    intro i hilo hihi
    have hp : g (i-1) = 9 := hpre (i-1) (by omega) (by omega)
    have hd := folded_delay_update g W (i-1) (by omega) ha.2.2.2.1
    rw [show i-1+1 = i by omega,
      show W-1-(i-1) = W-i by omega] at hd
    have hc := hhigh i (by omega) hihi
    simpa [hp, hc] using hd
  have hformula : ∀ i, 5 ≤ i → i ≤ j →
      nextColumns g W i = g i % 10 := by
    intro i hilo hihi
    have he := folded_emission_overflow g W i (by omega) hg
    rw [hlow i (by omega) hihi, hdelay i hilo hihi] at he
    simpa only [Nat.add_zero] using he
  obtain ⟨ho0, ho1, ho2, ho3, ho4⟩ := hprefix
  refine ⟨hg, hw,
    fun i hilo hihi => ⟨hlow i hilo hihi, hhigh i hilo hihi⟩,
    ho0, ho1, ho2, ho3, ho4, ?_, ?_⟩
  · intro i hilo hihi
    have he := hformula i hilo (by omega)
    simpa [hpre i (by omega) hihi] using he
  · have he := hformula j hjlo (Nat.le_refl j)
    omega

/-- Two actual successive growth steps return the first low marker to
its source value while exposing the exact second successor prefix. -/
theorem first_marker_two_step_output
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hjlo : 5 ≤ j) (hjhi : j < L-4)
    (hsmall : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    let g := nextColumns q L
    let W := nextWidth q L
    carry q L = 1 ∧ W = L+1 ∧
    (∀ i, 4 ≤ i → i ≤ j →
      carry q i = 1 ∧ carry q (L-i) = 0) ∧
    carry g W = 1 ∧ nextWidth g W = L+2 ∧
    (∀ i, 4 ≤ i → i ≤ j →
      carry g i = 0 ∧ carry g (W-i) = 1) ∧
    nextColumns g W 0 = 1 ∧ nextColumns g W 1 = 0 ∧
    nextColumns g W 2 = 10 ∧ nextColumns g W 3 = 0 ∧
    nextColumns g W 4 = 10 ∧
    (∀ i, 5 ≤ i → i < j → nextColumns g W i = 9) ∧
    nextColumns g W j = q j := by
  dsimp only
  obtain ⟨hcq, hw, hg0, hg1, hg2, hg3⟩ :=
    ZeroGapCarryCompletion.source_prefix_output
      q L ha (by omega) h0 h1 h2 h3
  obtain ⟨qports, gstrip, gmarker⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 (by omega) hjhi hsmall hpre
  have hin : carry q (L-4) = 0 :=
    (qports 4 (by omega) (by omega)).2
  have hg3zero : nextColumns q L 3 = 0 := hg3.trans hin
  have hga := NormalizationBridge.admissible_next q L ha
  have hjW : j < nextWidth q L := by omega
  have hmarkerlo : 10 ≤ nextColumns q L j := by omega
  have hmarkerhi : nextColumns q L j ≤ 18 := by omega
  obtain ⟨hcg, hwg, gports, he0, he1, he2, he3, he4, estrip, emarker⟩ :=
    high_marker_output_strip (nextColumns q L) (nextWidth q L) j hga
      hg0 hg1 hg2 hg3zero hjlo hjW gstrip hmarkerlo hmarkerhi
  exact ⟨hcq, hw, qports, hcg, by omega, gports,
    he0, he1, he2, he3, he4, estrip, by omega⟩

#print axioms high_marker_output_strip
#print axioms first_marker_two_step_output

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth
