import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn

/-!
Physical propagation of state-21 carry ports through an arbitrary nine strip.
Every row is the literal successor of one complete admissible source, at its
common nongrowth width. The next non-nine label uses the existing scalar
restriction; no product-graph table or inverse census is added.
This source is checkpoint-only until the frozen prerequisites are accepted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (image next_column_eq_image)
open ZeroGapMarkerState21NextColumn (state21_label_restriction)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Six actual boundary carries of one source and its two literal successors.
The high boundary is N-i; the following column's inward inlet is N-(i+1). -/
def State21Ports (e : Nat → Nat) (N i : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  carry e i = 0 ∧ carry h i = 0 ∧ carry k i = 0 ∧
  carry e (N-i) = 1 ∧ carry h (N-i) = 1 ∧ carry k (N-i) = 1

/-- A physical nine with low carry zero and outer high carry one forces
the inward high carry one, emits nine, and keeps the next low carry zero. -/
private theorem actual_nine_step
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q)
    (hi : i < N) (hc : carry q N = 0)
    (hnine : q i = 9) (hlow : carry q i = 0)
    (hhigh : carry q (N-i) = 1) :
    nextColumns q N i = 9 ∧
      carry q (i+1) = 0 ∧ carry q (N-(i+1)) = 1 := by
  have hreflect : N-1-i = N-(i+1) := by omega
  have hb := carry_bounded q N ha.2.2.1 (N-(i+1)) (Nat.sub_le _ _)
  have hback := (folded_carry_transition q N i hi ha.2.2.2.1).2
  rw [hhigh, hnine, hreflect] at hback
  have hin : carry q (N-(i+1)) = 1 := by omega
  have hout : nextColumns q N i = 9 := by
    have hh := folded_emission_no_overflow q N i hi ha.2.2.2.1 hc
    simpa only [hnine, hlow, hreflect, hin] using hh
  have hnext : carry q (i+1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hnine, hlow]
  exact ⟨hout, hnext, hin⟩

private theorem triple_nine_step
    (e : Nat → Nat) (N i : Nat) (ha : Admissible N e)
    (hi : i < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hp : State21Ports e N i) (hnine : e i = 9) :
    State21Ports e N (i+1) ∧
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9 := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    have hcH : carry h N = 0 := hc1
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  change carry e i = 0 ∧ carry h i = 0 ∧ carry k i = 0 ∧
    carry e (N-i) = 1 ∧ carry h (N-i) = 1 ∧ carry k (N-i) = 1 at hp
  rcases hp with ⟨elo, hlo, klo, ehi, hhi, khi⟩
  obtain ⟨h9, elo', ehi'⟩ := actual_nine_step e N i ha hi hc0 hnine elo ehi
  obtain ⟨k9, hlo', hhi'⟩ := actual_nine_step h N i haH hi hc1 h9 hlo hhi
  obtain ⟨m9, klo', khi'⟩ := actual_nine_step k N i haK hi hc2 k9 klo khi
  exact ⟨⟨elo', hlo', klo', ehi', hhi', khi'⟩, h9, k9, m9⟩

/-- Every boundary across the same actual nine strip retains all six ports;
each of the three successor rows equals nine throughout the open strip. -/
theorem physical_state21_nine_strip
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (huv : u ≤ v) (hv : v ≤ N)
    (hp : State21Ports e N u)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9) :
    (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
    (∀ i, u ≤ i → i < v →
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9) := by
  have hoffset : ∀ d, d ≤ v-u → State21Ports e N (u+d) := by
    intro d
    induction d with
    | zero =>
        intro _
        exact hp
    | succ d ih =>
        intro hd
        have hdi : u+d < v := by omega
        have hs := triple_nine_step e N (u+d) ha (by omega) hc0 hc1 hc2
          (ih (by omega)) (hstrip (u+d) (by omega) hdi)
        exact hs.1
  have hports : ∀ i, u ≤ i → i ≤ v → State21Ports e N i := by
    intro i hui hiv
    have hi : u+(i-u) = i := by omega
    simpa only [hi] using hoffset (i-u) (by omega)
  refine ⟨hports, ?_⟩
  intro i hui hiv
  exact (triple_nine_step e N i ha (by omega) hc0 hc1 hc2
    (hports i hui (Nat.le_of_lt hiv)) (hstrip i hui hiv)).2

/-- The previously established scalar state-21 restriction, bound to one
actual column of these three literal nongrowth successors. -/
private theorem actual_label_at_ports
    (e : Nat → Nat) (N i : Nat) (ha : Admissible N e)
    (hi : i < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hp : State21Ports e N i)
    (hsmall : nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) :
    e i = 9 ∨ e i = 14 ∨ e i = 17 ∨ e i = 18 := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    have hcH : carry h N = 0 := hc1
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  change carry e i = 0 ∧ carry h i = 0 ∧ carry k i = 0 ∧
    carry e (N-i) = 1 ∧ carry h (N-i) = 1 ∧ carry k (N-i) = 1 at hp
  rcases hp with ⟨elo, hlo, klo, ehi, hhi, khi⟩
  have hreflect : N-1-i = N-(i+1) := by omega
  have outH := next_column_eq_image e N i hi ha.2.2.2.1 hc0
  change h i = image (e i) (carry e i) (carry e (N-1-i)) at outH
  rw [elo, hreflect] at outH
  have outK := next_column_eq_image h N i hi haH.2.2.2.1 hc1
  change k i = image (h i) (carry h i) (carry h (N-1-i)) at outK
  rw [hlo, hreflect, outH] at outK
  have outM := next_column_eq_image k N i hi haK.2.2.2.1 hc2
  change m i = image (k i) (carry k i) (carry k (N-1-i)) at outM
  rw [klo, hreflect, outK] at outM
  have backE := (folded_carry_transition e N i hi ha.2.2.2.1).2
  change carry e (N-i) = (e i + carry e (N-1-i))/10 at backE
  rw [ehi, hreflect] at backE
  have backH := (folded_carry_transition h N i hi haH.2.2.2.1).2
  change carry h (N-i) = (h i + carry h (N-1-i))/10 at backH
  rw [hhi, hreflect, outH] at backH
  have backK := (folded_carry_transition k N i hi haK.2.2.2.1).2
  change carry k (N-i) = (k i + carry k (N-1-i))/10 at backK
  rw [khi, hreflect, outK] at backK
  change m i ≤ 9 at hsmall
  rw [outM] at hsmall
  exact state21_label_restriction (e i)
    (carry e (N-(i+1))) (carry h (N-(i+1))) (carry k (N-(i+1)))
    (ha.2.2.1 i hi)
    (carry_bounded e N ha.2.2.1 (N-(i+1)) (Nat.sub_le _ _))
    (carry_bounded h N haH.2.2.1 (N-(i+1)) (Nat.sub_le _ _))
    (carry_bounded k N haK.2.2.1 (N-(i+1)) (Nat.sub_le _ _))
    backE.symm backH.symm backK.symm hsmall

/-- If the same physical nine strip ends at a non-nine column inside the
word, a globally low third successor forces the exit label 14, 17, or 18. -/
theorem physical_state21_first_non_nine
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (huv : u ≤ v) (hv : v < N)
    (hp : State21Ports e N u)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9)
    (hnine : e v ≠ 9) :
    (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
    (∀ i, u ≤ i → i < v →
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
    (e v = 14 ∨ e v = 17 ∨ e v = 18) := by
  obtain ⟨hports, hout⟩ := physical_state21_nine_strip e N u v ha hc0 hc1 hc2
    huv (Nat.le_of_lt hv) hp hstrip
  have hchoices := actual_label_at_ports e N v ha hv hc0 hc1 hc2
    (hports v huv (Nat.le_refl v)) (hsmall v hv)
  have hexit : e v = 14 ∨ e v = 17 ∨ e v = 18 := by
    rcases hchoices with h9 | hrest
    · exact False.elim (hnine h9)
    · exact hrest
  exact ⟨hports, hout, hexit⟩

/-- A narrow boundary bridge for the original marker caller. The earlier
State21 source keeps its more general low-after-nine bridge private. -/
private theorem low_after_nine_image
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q)
    (hi : i < N) (hc : carry q N = 0)
    (hq : q i = 9) (hhigh : carry q (N-1-i) = 1)
    (hout : nextColumns q N i = 9) :
    carry q (i+1) = 0 := by
  have hl := carry_bounded q N ha.2.2.1 i (Nat.le_of_lt hi)
  have hh := next_column_eq_image q N i hi ha.2.2.2.1 hc
  rw [hq, hhigh] at hh
  have himage : image 9 (carry q i) 1 = 9 := hh.symm.trans hout
  have hnext := (folded_carry_transition q N i hi ha.2.2.2.1).1
  rw [hq] at hnext
  unfold image at himage
  omega

/-- Thin application to the original complete source: a nonempty marker
four followed by a second-growth four starts the physical state-21 strip
at j+2. Every later port and exit belongs to that SAME five-step history. -/
theorem physical_four_marker_next_four_nine_strip
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (huv : j+2 ≤ v) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    v < N →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    e v ≠ 9 →
    (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
    (∀ i, j+2 ≤ i → i < v →
      nextColumns e N i = 9 ∧
      nextColumns (nextColumns e N) N i = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
    (e v = 14 ∨ e v = 17 ∨ e v = 18) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → v < N →
    (∀ i, j+2 ≤ i → i < v → e i = 9) → e v ≠ 9 → _
  intro hc0 hc1 hc2 hsmall hEfour hv hstrip hnine
  have hforced :=
    ZeroGapMarkerNeighbourRestrictions.physical_four_marker_next_four
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change h (j+1) = 9 ∧ k (j+1) = 9 ∧ m (j+1) = 9 ∧
    carry e (N-(j+2)) = 1 ∧ carry h (N-(j+2)) = 1 ∧
    carry k (N-(j+2)) = 1 at hforced
  rcases hforced with ⟨hh9, hk9, hm9, ehi, hhi, khi⟩
  have hi1 : j+1 < N := by omega
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have haK : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N haH
  have hreflect : N-1-(j+1) = N-(j+2) := by omega
  have elo : carry e (j+2) = 0 := by
    have hb := carry_bounded e N ea.2.2.1 (j+1) (Nat.le_of_lt hi1)
    change (e (j+1) + carry e (j+1))/10 = 0
    rw [hEfour]
    omega
  have hlo : carry h (j+2) = 0 :=
    low_after_nine_image h N (j+1) haH hi1 hc1 hh9
      (by simpa only [hreflect] using hhi) hk9
  have klo : carry k (j+2) = 0 :=
    low_after_nine_image k N (j+1) haK hi1 hc2 hk9
      (by simpa only [hreflect] using khi) hm9
  have hp : State21Ports e N (j+2) := ⟨elo, hlo, klo, ehi, hhi, khi⟩
  exact physical_state21_first_non_nine e N (j+2) v ea hc0 hc1 hc2
    hsmall huv hv hp hstrip hnine

#print axioms physical_state21_nine_strip
#print axioms physical_state21_first_non_nine
#print axioms physical_four_marker_next_four_nine_strip

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip
