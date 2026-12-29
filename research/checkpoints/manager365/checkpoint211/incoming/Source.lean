import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-! SAME-row endpoint restrictions. The two-NG balance is the literal
balance retained as hI.2.1 by the unchanged actual85089 record.
No prefix length or new actual row is selected. All statements in this
packet remain SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

/-- The right cut of the saved local E5/E4/E15 control. This record is
a conditional port pattern, not an additional original caller premise. -/
structure AncestralClosingCut (A B Y Z : Nat → Nat) (V U c : Nat) : Prop where
  earlier_low : carry Y c = 1
  earlier_back : backCarry Y V c = 1
  oldest_low : carry Z c = 0
  oldest_back : backCarry Z V c = 1
  incoming_low : carry A c = 0
  incoming_back : backCarry A V c = 0
  previous_incoming : A (c - 1) = 0
  source_low : carry B c = 0
  source_back : backCarry B U c = 0

/-- All three reflected cuts are zero; the low cuts are 1/1/0.
These are cuts of the SAME complete final-low word. -/
structure TerminalOneOneZeroCut (E : Nat → Nat) (L i : Nat) : Prop where
  source_low : carry E i = 1
  source_back : backCarry E L i = 0
  first_low : carry (row1 E L) i = 1
  first_back : backCarry (row1 E L) L i = 0
  second_low : carry (row2 E L) i = 0
  second_back : backCarry (row2 E L) L i = 0

private theorem quotient_bounds (n c : Nat) (h : c = n / 10) :
    10 * c ≤ n ∧ n ≤ 10 * c + 9 := by
  have hm := Nat.mod_lt n (by decide : 0 < 10)
  have he := Nat.mod_add_div n 10
  rw [← h] at he
  omega

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hz : carry q L = 0)
    (hm : ∀ k, k < L → nextColumns q L k = r k) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [hm i hi, backCarry, idx] using h

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ k, k < L + 1 → nextColumns q L k = r k)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have idx : L - (i - 1) = L - i + 1 := by omega
  simpa only [hm i (by omega), backCarry, idx] using h

/-- Full reflection identifies the two cuts on each side of an odd
central column. The inherited balance is used literally. -/
theorem odd_central_incoming_balance (A Y Z : Nat → Nat) (V c : Nat)
    (hV : V = 2 * c + 1)
    (hBalance :
      A c + 10 * (carry Y (c + 1) + backCarry Y V c) +
        20 * (carry Z (c + 1) + backCarry Z V c) =
        4 * Z c + carry Y c + backCarry Y V (c + 1) +
          2 * carry Z c + 2 * backCarry Z V (c + 1)) :
    A c + 20 * carry Y (c + 1) + 40 * carry Z (c + 1) =
      4 * Z c + 2 * carry Y c + 4 * carry Z c := by
  have hidx : V - c = c + 1 := by omega
  have hnext : V - (c + 1) = c := by omega
  have h := hBalance
  simp only [backCarry, hidx, hnext] at h
  omega

private theorem centre_scalar (a z : Nat)
    (ha : a ≤ 9) (hz : z % 2 = 0) (h : a + 60 = 4 * z + 2) :
    z = 16 ∧ a = 6 := by
  omega

/-- At the indicated odd centre the saved incoming ports force the
SAME Z/A/B/G coefficients 16/6/6/12 and reflected G carry one. -/
theorem odd_closing_cut_forces_twelve
    (A B G E Y Z : Nat → Nat) (V U c : Nat)
    (hC : CoupledRows A B G E V U) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hV : V = 2 * c + 1)
    (hCut : AncestralClosingCut A B Y Z V U c) :
    Z c = 16 ∧ A c = 6 ∧ B c = 6 ∧ G c = 12 ∧
      backCarry G U c = 1 := by
  have hc0 : 0 < c := by
    by_cases hc : c = 0
    · have h := hCut.earlier_low
      simp only [hc, carry] at h
      omega
    · omega
  have hc : c < V := by omega
  have hwidth := hC.width
  have hidx : V - c = c + 1 := by omega
  have hYnext : carry Y (c + 1) = 1 := by
    simpa only [backCarry, hidx] using hCut.earlier_back
  have hZnext : carry Z (c + 1) = 1 := by
    simpa only [backCarry, hidx] using hCut.oldest_back
  have hAnext : carry A (c + 1) = 0 := by
    simpa only [backCarry, hidx] using hCut.incoming_back
  have aq : carry A (c + 1) = A c / 10 := by
    change (A c + carry A c) / 10 = A c / 10
    rw [hCut.incoming_low, Nat.add_zero]
  have aqB := quotient_bounds (A c) (carry A (c + 1)) aq
  have ha9 : A c ≤ 9 := by omega
  have hCentre : c = V - 1 - c := by omega
  have hEven := hZ.2.2.2.2 c hc hCentre
  have bal := odd_central_incoming_balance A Y Z V c hV (hBalance c hc)
  rw [hYnext, hZnext, hCut.earlier_low, hCut.oldest_low] at bal
  obtain ⟨hZ16, hA6⟩ := centre_scalar (A c) (Z c) ha9 hEven (by omega)
  have hAprevBack : backCarry A V (c - 1) = 0 := by
    have h := backward A V (c - 1) hC.incoming_admissible (by omega)
    have hi : c - 1 + 1 = c := by omega
    simpa only [hi, hCut.previous_incoming, hCut.incoming_back,
      Nat.reduceAdd, Nat.reduceDiv] using h
  have hmap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have hAB := growing A B V c hC.incoming_admissible
    hC.incoming_growing hmap hc0 hc
  rw [hAnext, hAprevBack, hA6, hCut.previous_incoming,
    hCut.incoming_low, hCut.incoming_back] at hAB
  have hB6 : B c = 6 := by omega
  have hBnext : carry B (c + 1) = 0 := by
    change (B c + carry B c) / 10 = 0
    simp only [hB6, hCut.source_low, Nat.reduceAdd, Nat.reduceDiv]
  have hBidx : U - (c + 1) = c + 1 := by omega
  have hBbackNext : backCarry B U (c + 1) = 0 := by
    simpa only [backCarry, hBidx] using hBnext
  have hBG := nongrowing B G U c hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  rw [hBnext, hCut.source_back, hB6, hCut.source_low, hBbackNext] at hBG
  have hG12 : G c = 12 := by omega
  have gback := backward G U c hC.outgoing.middle_admissible (by omega)
  rw [hG12] at gback
  have gQB := quotient_bounds (12 + backCarry G U (c + 1))
    (backCarry G U c) gback
  have gBit := backCarry_bounded G U c hC.outgoing.middle_admissible.2.2.1
  have hGb : backCarry G U c = 1 := by omega
  exact ⟨hZ16, hA6, hB6, hG12, hGb⟩

/-- This closing pattern with reflected G zero cannot be the even
central cut or the following odd central column. All earlier prefixes,
including arbitrary incoming-nine intervals, remain unrestricted. -/
theorem closing_cut_stays_before_centre
    (A B G E Y Z : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1)) :
    ∀ c, AncestralClosingCut A B Y Z V U c →
      backCarry G U c = 0 → 2 * c ≤ V → 2 * c + 2 ≤ V := by
  intro c hCut hG0 hLeft
  by_cases hDone : 2 * c + 2 ≤ V
  · exact hDone
  · have hCases : V = 2 * c ∨ V = 2 * c + 1 := by omega
    rcases hCases with hEven | hOdd
    · have hidx : V - c = c := by omega
      have hEq : backCarry Z V c = carry Z c := by
        simp only [backCarry, hidx]
      have hz0 := hCut.oldest_low
      have hz1 := hCut.oldest_back
      omega
    · have h := odd_closing_cut_forces_twelve A B G E Y Z V U c
        hC hZ hBalance hOdd hCut
      have hg1 := h.2.2.2.2
      omega

/-- A complete final-low word cannot continue the 1/1/0 low cuts
with three reflected zeros using a positive E coefficient. -/
theorem terminal_one_one_zero_forces_zero (E : Nat → Nat) (L i : Nat)
    (hC : LowWordContext E L) (hi : i < L)
    (hCut : TerminalOneOneZeroCut E L i) :
    E i = 0 ∧ row1 E L i = 1 ∧
      (row2 E L i = 3 ∨ row2 E L i = 4) := by
  have hF : Admissible L (row1 E L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next E L hC.admissible
  have hH : Admissible L (row2 E L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 E L) L hF
  have eBack := backward E L i hC.admissible hi
  have fBack := backward (row1 E L) L i hF hi
  have hBack := backward (row2 E L) L i hH hi
  rw [hCut.source_back] at eBack
  rw [hCut.first_back] at fBack
  rw [hCut.second_back] at hBack
  have eQB := quotient_bounds (E i + backCarry E L (i + 1)) 0 eBack
  have fQB := quotient_bounds
    (row1 E L i + backCarry (row1 E L) L (i + 1)) 0 fBack
  have hQB := quotient_bounds
    (row2 E L i + backCarry (row2 E L) L (i + 1)) 0 hBack
  have he9 : E i ≤ 9 := by omega
  have hf9 : row1 E L i ≤ 9 := by omega
  have hh9 : row2 E L i ≤ 9 := by omega
  have eEq := nongrowing E (row1 E L) L i hC.admissible
    hC.source_nongrowing (by intro k hk; rfl) hi
  have fEq := nongrowing (row1 E L) (row2 E L) L i hF
    hC.first_nongrowing (by intro k hk; rfl) hi
  have hEq := nongrowing (row2 E L) (row3 E L) L i hH
    hC.second_nongrowing (by intro k hk; rfl) hi
  have hNext : carry (row2 E L) (i + 1) = 0 := by
    change (row2 E L i + carry (row2 E L) i) / 10 = 0
    rw [hCut.second_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  rw [hNext, hCut.second_back, hCut.second_low] at hEq
  have hLow := hC.whole_low i hi
  have hh4 : row2 E L i ≤ 4 := by omega
  have hfNot9 : row1 E L i ≠ 9 := by
    intro hf
    have hfb0 : backCarry (row1 E L) L (i + 1) = 0 := by omega
    have fNext : carry (row1 E L) (i + 1) = 1 := by
      change (row1 E L i + carry (row1 E L) i) / 10 = 1
      simp only [hf, hCut.first_low, Nat.reduceAdd, Nat.reduceDiv]
    have h := fEq
    rw [fNext, hCut.first_back, hf, hCut.first_low, hfb0] at h
    omega
  have hf8 : row1 E L i ≤ 8 := by omega
  have fNext : carry (row1 E L) (i + 1) = 0 := by
    change (row1 E L i + carry (row1 E L) i) / 10 = 0
    rw [hCut.first_low]
    exact Nat.div_eq_of_lt (by omega)
  rw [fNext, hCut.first_back, hCut.first_low] at fEq
  have hf1 : row1 E L i ≤ 1 := by omega
  have heNot9 : E i ≠ 9 := by
    intro he
    have heb0 : backCarry E L (i + 1) = 0 := by omega
    have eNext : carry E (i + 1) = 1 := by
      change (E i + carry E i) / 10 = 1
      simp only [he, hCut.source_low, Nat.reduceAdd, Nat.reduceDiv]
    have h := eEq
    rw [eNext, hCut.source_back, he, hCut.source_low, heb0] at h
    omega
  have he8 : E i ≤ 8 := by omega
  have eNext : carry E (i + 1) = 0 := by
    change (E i + carry E i) / 10 = 0
    rw [hCut.source_low]
    exact Nat.div_eq_of_lt (by omega)
  rw [eNext, hCut.source_back, hCut.source_low] at eEq
  have he0 : E i = 0 := by omega
  have hfOne : row1 E L i = 1 := by omega
  have hhCases : row2 E L i = 3 ∨ row2 E L i = 4 := by omega
  exact ⟨he0, hfOne, hhCases⟩

/-- The saved three-cell control ends with G=5 and the displayed next
cuts. In a complete SAME final-low frame these cuts cannot follow a
left-half high index k. The room bound is derived internally. -/
theorem no_five_tail_after_left_high (A B G E : Nat → Nat) (V U k : Nat)
    (hC : CoupledRows A B G E V U)
    (hk : 2 ≤ k) (hHalf : 2 * k < U + 1) :
    ¬ (G k = 5 ∧ carry G (k + 1) = 0 ∧
      backCarry G U (k + 1) = 0 ∧
      TerminalOneOneZeroCut E (U + 1) (k + 1)) := by
  rintro ⟨hG5, hGl0, hGb0, hCut⟩
  have hc : k + 1 < U := by omega
  have hGback := backward G U (k + 1) hC.outgoing.middle_admissible hc
  rw [hGb0] at hGback
  have gQB := quotient_bounds
    (G (k + 1) + backCarry G U (k + 1 + 1)) 0 hGback
  have hG9 : G (k + 1) ≤ 9 := by omega
  have hGlNext : carry G (k + 1 + 1) = 0 := by
    change (G (k + 1) + carry G (k + 1)) / 10 = 0
    rw [hGl0, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have hGprevBack : backCarry G U k = 0 := by
    have h := backward G U k hC.outgoing.middle_admissible (by omega)
    simpa only [hG5, hGb0, Nat.reduceAdd, Nat.reduceDiv] using h
  have ge := growing G E U (k + 1) hC.outgoing.middle_admissible
    hC.outgoing.middle_growing hC.outgoing.middle_columns (by omega) hc
  simp only [Nat.add_sub_cancel] at ge
  rw [hGlNext, hGprevBack, hG5, hGl0, hGb0] at ge
  have he0 := (terminal_one_one_zero_forces_zero E (U + 1) (k + 1)
    hC.final_low (by omega) hCut).1
  omega

#print axioms odd_central_incoming_balance
#print axioms odd_closing_cut_forces_twelve
#print axioms closing_cut_stays_before_centre
#print axioms terminal_one_one_zero_forces_zero
#print axioms no_five_tail_after_left_high

end Direct196Nongrowth.KFourUnitFourIncomingEndpointCore
