import P196.DigitCarry.Centres.CentreAbstraction.States

namespace PaperCentreAbstraction

open DecimalDigits FoldedDecimal PaperLowCenters

theorem odd_actual (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (ho : L % 2 = 1) :
    (carry q L = 0 → OO (center q L) (center (nextColumns q L) (nextWidth q L))) ∧
    (carry q L = 1 → OE (center q L) (center (nextColumns q L) (nextWidth q L))) := by
  let m := (L-1)/2
  have hlen : L = 2*m+1 := by dsimp [m]; omega
  have hm : m < L := center_index L ha.1
  have hr := ha.2.2.1 m hm
  have he := ha.2.2.2.2 m hm (by omega)
  have hb := carry_bounded q L ha.2.2.1 m (by omega)
  have hold : center q L = q m := rfl
  constructor
  · intro hc
    have hw : nextWidth q L = L := by simp [nextWidth, hc]
    have hn : center (nextColumns q L) (nextWidth q L) = nextColumns q L m := by
      rw [hw]; rfl
    rw [hold, hn]
    have hh := odd_center_no_overflow q m (by simpa only [←hlen] using hc)
    rw [←hlen] at hh
    rw [hh]
    exact odd_no_arithmetic _ _ hr he hb
  · intro hc
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hc]
    have hi : (L+1-1)/2 = m := by omega
    have hn : center (nextColumns q L) (nextWidth q L) = nextColumns q L m := by
      simp only [center, hw, hi]
    rw [hold, hn]
    by_cases hm0 : m = 0
    · have hL : L = 1 := by omega
      have hz := RunAncestry.next_overflow_zero q L ha hc
      rw [hm0, hz]
      have hc' : q 0 / 10 = 1 := by simpa only [hL, carry, Nat.add_zero] using hc
      exact odd_single_arithmetic _ (by simpa only [hm0] using hr) hc'
    · have hy : q (m+1) = q (m-1) := by
        have h := ha.2.2.2.1 (m+1) (by omega)
        simpa only [show L-1-(m+1) = m-1 by omega] using h
      have hprev : carry q m = (q (m-1)+carry q (m-1))/10 :=
        RunAncestry.carry_pred q m (by omega)
      have hh := odd_center_overflow q m (by simpa only [←hlen] using hc)
      rw [←hlen] at hh
      have hx : extended q L (m+1) =
          (q (m-1)+(q m+(q (m-1)+carry q (m-1))/10)/10)%10 := by
        simp only [extended, show m+1 < L by omega, if_true, output, hy, carry, hprev]
      rw [hh, hx, hprev]
      exact odd_over_arithmetic _ _ _ hr he (ha.2.2.1 _ (by omega))
        (carry_bounded q L ha.2.2.1 _ (by omega))

theorem even_actual (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (he : L % 2 = 0) :
    (carry q L = 0 → EE (center q L) (center (nextColumns q L) (nextWidth q L))) ∧
    (carry q L = 1 → EO (center q L) (center (nextColumns q L) (nextWidth q L))) := by
  let m := (L-1)/2
  have hpos := ha.1
  have hlen : L = 2*m+2 := by dsimp [m]; omega
  have hm : m < L := center_index L ha.1
  have hr := ha.2.2.1 m hm
  have hb := carry_bounded q L ha.2.2.1 m (by omega)
  have hold : center q L = q m := rfl
  have hs : q (m+1) = q m := by
    have h := ha.2.2.2.1 m hm
    simpa only [show L-1-m = m+1 by omega] using h.symm
  constructor
  · intro hc
    have hw : nextWidth q L = L := by simp [nextWidth, hc]
    have hn : center (nextColumns q L) (nextWidth q L) = nextColumns q L m := by
      rw [hw]; rfl
    rw [hold, hn, folded_emission_no_overflow q L m hm ha.2.2.2.1 hc,
      show L-1-m = m+1 by omega, carry]
    exact even_no_arithmetic _ _ hr hb
  · intro hc
    have hw : nextWidth q L = L+1 := by simp [nextWidth, hc]
    have hi : (L+1-1)/2 = m+1 := by omega
    have hn : center (nextColumns q L) (nextWidth q L) = nextColumns q L (m+1) := by
      simp only [center, hw, hi]
    rw [hold, hn]
    have hh := even_center_overflow q (m+1)
      (by simpa only [show 2*(m+1) = L by omega] using hc)
    rw [show 2*(m+1) = L by omega] at hh
    rw [hh]
    have hx : extended q L (m+1) = (q m+(q m+carry q m)/10)%10 := by
      simp only [extended, show m+1 < L by omega, if_true, output, hs, carry]
    rw [hx]
    exact even_over_arithmetic _ _ hr hb

/-- Every actual full-word transition lies in the displayed 188-edge table.
The entering carry, final carry, and width are derived from the whole input. -/
theorem transition_sound (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s t : State) (hs : Matches s L q)
    (ht : Matches t (nextWidth q L) (nextColumns q L)) : Edge s t := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  have hp : parity s = 0 ∨ parity s = 1 := by unfold parity; split <;> simp
  unfold Edge
  rcases hp with hp | hp
  · simp only [hp, Nat.zero_ne_one, if_false]
    have he : L % 2 = 0 := hs.1.trans hp
    have hh := even_actual q L ha he
    by_cases hz : carry q L = 0
    · have hw : nextWidth q L = L := by simp [nextWidth, hz]
      have htp : parity t = 0 := by have htpar := ht.1; rw [hw] at htpar; omega
      simp only [htp, Nat.zero_ne_one, if_false]
      simpa only [hs.2, ht.2] using hh.1 hz
    · have hc1 : carry q L = 1 := by omega
      have hw : nextWidth q L = L+1 := by simp [nextWidth, hz]
      have htp : parity t = 1 := by have htpar := ht.1; rw [hw] at htpar; omega
      simp only [htp, if_true]
      simpa only [hs.2, ht.2] using hh.2 hc1
  · simp only [hp, if_true]
    have ho : L % 2 = 1 := hs.1.trans hp
    have hh := odd_actual q L ha ho
    by_cases hz : carry q L = 0
    · have hw : nextWidth q L = L := by simp [nextWidth, hz]
      have htp : parity t = 1 := by have htpar := ht.1; rw [hw] at htpar; omega
      simp only [htp, if_true]
      simpa only [hs.2, ht.2] using hh.1 hz
    · have hc1 : carry q L = 1 := by omega
      have hw : nextWidth q L = L+1 := by simp [nextWidth, hz]
      have htp : parity t = 0 := by have htpar := ht.1; rw [hw] at htpar; omega
      simp only [htp, Nat.zero_ne_one, if_false]
      simpa only [hs.2, ht.2] using hh.2 hc1

end PaperCentreAbstraction
