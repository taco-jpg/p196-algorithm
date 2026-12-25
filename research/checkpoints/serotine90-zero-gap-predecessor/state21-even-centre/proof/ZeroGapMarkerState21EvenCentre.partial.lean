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
    have hbad : (11 : Nat) ≤ 9 := by
      simpa only [hm11] using hsmall v hi
    exact False.elim ((by decide : ¬ (11 : Nat) ≤ 9) hbad)

#print axioms physical_state21_even_centre_pair_is_seventeen

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre
