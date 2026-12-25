import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

/-!
The even centre pair of the SAME three nongrowth rows has label seventeen.
Combining that fact with the SAME two-growth predecessor excludes equality
in the preceding source-centre bound. No finite transition table is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem even_pair_indices (N v : Nat) (hN : N = 2*v+2) :
    v < N ∧ N-1-v = v+1 := by
  omega

/-- At an even centre pair, the reflected inward carry is the outgoing
low carry of the SAME column. -/
private theorem even_pair_profile
    (q : Nat → Nat) (N v : Nat) (ha : Admissible N q)
    (hc : carry q N = 0) (hlo : carry q v = 0)
    (hN : N = 2*v+2) :
    carry q (N-v) = (q v+q v/10)/10 ∧
      nextColumns q N v = q v%10+(q v+q v/10)%10 := by
  obtain ⟨hi, hin⟩ := even_pair_indices N v hN
  have hnext : carry q (v+1) = q v/10 := by
    simpa only [hlo, Nat.add_zero] using
      (folded_carry_transition q N v hi ha.2.2.2.1).1
  have hback := (folded_carry_transition q N v hi ha.2.2.2.1).2
  have hout := folded_emission_no_overflow q N v hi ha.2.2.2.1 hc
  constructor
  · simpa only [hin, hnext] using hback
  · simpa only [hin, hlo, Nat.add_zero, hnext] using hout

/-- At N=2*v+2 the actual state-21 centre pair is seventeen. Every carry,
emission, and final-low premise belongs to the SAME physical history. -/
theorem physical_state21_even_centre_pair_is_seventeen
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hp : State21Ports e N v) (hcentre : N = 2*v+2) :
    e v = 17 := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hi := (even_pair_indices N v hcentre).1
  change carry e v = 0 ∧ carry h v = 0 ∧ carry k v = 0 ∧
    carry e (N-v) = 1 ∧ carry h (N-v) = 1 ∧ carry k (N-v) = 1 at hp
  obtain ⟨elo, hlo, klo, ehi, hhi, khi⟩ := hp
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    have hcH : carry h N = 0 := hc1
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have eData := even_pair_profile e N v ha hc0 elo hcentre
  change carry e (N-v) = (e v+e v/10)/10 ∧
    h v = e v%10+(e v+e v/10)%10 at eData
  have hData := even_pair_profile h N v haH hc1 hlo hcentre
  change carry h (N-v) = (h v+h v/10)/10 ∧
    k v = h v%10+(h v+h v/10)%10 at hData
  have kData := even_pair_profile k N v haK hc2 klo hcentre
  change carry k (N-v) = (k v+k v/10)/10 ∧
    m v = k v%10+(k v+k v/10)%10 at kData
  have hnine : e v ≠ 9 := by
    intro h9
    have hh := eData.1
    rw [ehi, h9] at hh
    exact Nat.one_ne_zero hh
  have hempty : ∀ i, v ≤ i → i < v → e i = 9 := by
    intro i hvi hiv
    exact False.elim ((Nat.not_lt_of_ge hvi) hiv)
  have hp' : State21Ports e N v := ⟨elo, hlo, klo, ehi, hhi, khi⟩
  obtain ⟨_, _, hlabels⟩ :=
    ZeroGapMarkerState21NineStrip.physical_state21_first_non_nine
      e N v v ha hc0 hc1 hc2 hsmall (Nat.le_refl v) hi hp' hempty hnine
  rcases hlabels with h14 | h17 | h18
  · have hh9 : h v = 9 := by simpa only [h14] using eData.2
    have hh := hData.1
    rw [hhi, hh9] at hh
    exact False.elim (Nat.one_ne_zero hh)
  · exact h17
  · have hh17 : h v = 17 := by simpa only [h18] using eData.2
    have hk15 : k v = 15 := by simpa only [hh17] using hData.2
    have hm11 : m v = 11 := by simpa only [hk15] using kData.2
    have hmSmall : m v ≤ 9 := hsmall v hi
    have hbad : (11 : Nat) ≤ 9 := by
      simpa only [hm11] using hmSmall
    exact False.elim ((by decide : ¬ (11 : Nat) ≤ 9) hbad)

private theorem odd_growth_centre_indices (W v : Nat)
    (hv0 : 0 < v) (hW : W = 2*v+1) :
    v < W ∧ v-1 < W ∧ W-(v-1) = W-v+1 ∧
      W-1-(v-1) = W-v ∧ W-v = v+1 ∧ v = W-1-v := by
  omega

/-- The first-growth odd centre is an even paired coefficient. Its actual
low-one/high-zero ports and preceding nine cannot emit seventeen. -/
private theorem odd_growth_centre_cannot_emit_seventeen
    (g : Nat → Nat) (W v : Nat) (ha : Admissible W g)
    (hc : carry g W = 1) (hv0 : 0 < v) (hW : W = 2*v+1)
    (hprev : g (v-1) = 9) (hlo : carry g v = 1)
    (hhi : carry g (W-v) = 0) (hout : nextColumns g W v = 17) :
    False := by
  obtain ⟨hi, hprevIn, houterIndex, hinIndex, hnextIndex, hmirror⟩ :=
    odd_growth_centre_indices W v hv0 hW
  have hnext : carry g (v+1) = 0 := by
    simpa only [hnextIndex] using hhi
  have hback := (folded_carry_transition g W (v-1) hprevIn ha.2.2.2.1).2
  have houter : carry g (W-v+1) = 0 := by
    simpa only [houterIndex, hinIndex, hprev, hhi] using hback
  have he := next_column_overflow_interior g W v hv0 hi ha.2.2.2.1 hc
  have hvalue : (17 : Nat) = g v+10 := by
    simpa only [hout, hnext, houter, hprev, hlo, hhi,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.add_assoc] using he
  have hg7 : g v = 7 :=
    Nat.add_right_cancel (show g v+10 = 7+10 from hvalue.symm)
  have hparity := ha.2.2.2.2 v hi hmirror
  rw [hg7] at hparity
  exact (by decide : ¬ (7 : Nat)%2 = 0) hparity

private theorem six_implies_five (j : Nat) (h : 6 ≤ j) : 5 ≤ j := by
  omega

private theorem source_equality_if_not_strict (L v : Nat)
    (hbound : 2*v ≤ L) (hnot : ¬ 2*v < L) : L = 2*v := by
  omega

private theorem preceding_growth_nine_index (j v : Nat) (h : j+2 ≤ v) :
    0 < v ∧ j+1 ≤ v-1 ∧ v-1 < v := by
  omega

/-- Retain the SAME witness and every strip conclusion of the preceding
source theorem. Odd-centre parity in its actual first-growth predecessor
strengthens the source bound from 2*v <= L to 2*v < L. -/
theorem physical_four_marker_source_strict_centre_exit
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    ∃ v, j+2 ≤ v ∧ 2*v < L ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, j+2 ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) ∧
      (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
      (∀ i, j ≤ i → i < v →
        q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
        carry q (i+1) = carry q (L-i)) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hEfour
  obtain ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
      hgstrip, hgports, hqstrip⟩ :=
    ZeroGapMarkerState21SourceAlternation.physical_four_marker_source_centre_exit
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change (∀ i, j+1 ≤ i → i < v → g i = 9) at hgstrip
  change (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) at hgports
  obtain ⟨_, hW, _, hcg, hN, _, _, _, _, _, _, _, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 (six_implies_five j hj0) hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have hstrict : 2*v < L := by
    by_cases hs : 2*v < L
    · exact hs
    · have hL := source_equality_if_not_strict L v hbound hs
      have hNcentre : N = 2*v+2 := by simpa only [hL] using hN
      have hWcentre : W = 2*v+1 := by simpa only [hL] using hW
      have he17 : e v = 17 :=
        physical_state21_even_centre_pair_is_seventeen e N v ea hc0 hc1 hc2
          hsmall (hports v huv (Nat.le_refl v)) hNcentre
      obtain ⟨hv0, hpStart, hpEnd⟩ := preceding_growth_nine_index j v huv
      have hprev : g (v-1) = 9 := hgstrip (v-1) hpStart hpEnd
      have hgp := hgports v huv (Nat.le_refl v)
      exact False.elim (odd_growth_centre_cannot_emit_seventeen
        g W v ga hcg hv0 hWcentre hprev hgp.1 hgp.2 he17)
  exact ⟨v, huv, hstrict, hnine, hstrip, hports, houtputs, hlabels,
    hgstrip, hgports, hqstrip⟩

#print axioms physical_state21_even_centre_pair_is_seventeen
#print axioms physical_four_marker_source_strict_centre_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre
