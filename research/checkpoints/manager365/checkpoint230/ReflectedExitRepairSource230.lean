import P196.Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

/-! Remaining zero/zero reflected E/F exit allocation.
All inherited rows and true carries remain correlated. The third
reflected bit is derived, not fixed as a new caller premise.
SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourReflectedExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

set_option autoImplicit false
set_option Elab.async false

structure ZeroZeroExitCut (E : Nat → Nat) (L i : Nat) : Prop where
  source_low : carry E i = 1
  source_back : backCarry E L i = 0
  first_low : carry (row1 E L) i = 1
  first_back : backCarry (row1 E L) L i = 0
  second_low : carry (row2 E L) i = 0

structure ReflectedNineWordStep (E : Nat → Nat) (L i : Nat) : Prop where
  source_value : E i = 9
  first_value : row1 E L i = 9
  second_value : row2 E L i = 9
  final_value : row3 E L i = 9
  second_back : backCarry (row2 E L) L i = 1
  source_next_low : carry E (i + 1) = 1
  source_next_back : backCarry E L (i + 1) = 0
  first_next_low : carry (row1 E L) (i + 1) = 1
  first_next_back : backCarry (row1 E L) L (i + 1) = 0
  second_next_low : carry (row2 E L) (i + 1) = 0
  second_next_back : backCarry (row2 E L) L (i + 1) = 1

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

/-- At a positive continuation with the reflected E/F bits zero,
the SAME complete final-low word forces the remaining H bit to one
and retains the exact nine step. This is a necessary allocation. -/
theorem positive_zero_zero_cut_forces_nine (E : Nat → Nat) (L i : Nat)
    (hC : LowWordContext E L) (hi : i < L)
    (hCut : ZeroZeroExitCut E L i) (hPositive : 5 ≤ E i) :
    ReflectedNineWordStep E L i := by
  have hF : Admissible L (row1 E L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next E L hC.admissible
  have hH : Admissible L (row2 E L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 E L) L hF
  have er := backward E L i hC.admissible hi
  have fr := backward (row1 E L) L i hF hi
  rw [hCut.source_back] at er
  rw [hCut.first_back] at fr
  have eb := quotient_bounds (E i + backCarry E L (i + 1)) 0 er
  have fb := quotient_bounds
    (row1 E L i + backCarry (row1 E L) L (i + 1)) 0 fr
  have he9 : E i ≤ 9 := by omega
  have hf9 : row1 E L i ≤ 9 := by omega
  have eEq := nongrowing E (row1 E L) L i hC.admissible
    hC.source_nongrowing (by intro k hk; rfl) hi
  have hE9 : E i = 9 := by
    by_cases he : E i = 9
    · exact he
    · have hNext : carry E (i + 1) = 0 := by
        change (E i + carry E i) / 10 = 0
        rw [hCut.source_low]
        exact Nat.div_eq_of_lt (by omega)
      have h := eEq
      rw [hNext, hCut.source_back, hCut.source_low] at h
      omega
  have hEb : backCarry E L (i + 1) = 0 := by omega
  have hEl : carry E (i + 1) = 1 := by
    change (E i + carry E i) / 10 = 1
    simp only [hE9, hCut.source_low, Nat.reduceAdd, Nat.reduceDiv]
  rw [hEl, hCut.source_back, hE9, hCut.source_low, hEb] at eEq
  have hF9 : row1 E L i = 9 := by omega
  have hFb : backCarry (row1 E L) L (i + 1) = 0 := by omega
  have hFl : carry (row1 E L) (i + 1) = 1 := by
    change (row1 E L i + carry (row1 E L) i) / 10 = 1
    simp only [hF9, hCut.first_low, Nat.reduceAdd, Nat.reduceDiv]
  have fEq := nongrowing (row1 E L) (row2 E L) L i hF
    hC.first_nongrowing (by intro k hk; rfl) hi
  rw [hFl, hCut.first_back, hF9, hCut.first_low, hFb] at fEq
  have hH9 : row2 E L i = 9 := by omega
  have hHl : carry (row2 E L) (i + 1) = 0 := by
    change (row2 E L i + carry (row2 E L) i) / 10 = 0
    simp only [hH9, hCut.second_low, Nat.reduceAdd, Nat.reduceDiv]
  have hr := backward (row2 E L) L i hH hi
  rw [hH9] at hr
  have hb0 := backCarry_bounded (row2 E L) L i hH.2.2.1
  have hb1 := backCarry_bounded (row2 E L) L (i + 1) hH.2.2.1
  have hrB := quotient_bounds (9 + backCarry (row2 E L) L (i + 1))
    (backCarry (row2 E L) L i) hr
  have hEq := nongrowing (row2 E L) (row3 E L) L i hH
    hC.second_nongrowing (by intro k hk; rfl) hi
  rw [hHl, hH9, hCut.second_low] at hEq
  have hDlow := hC.whole_low i hi
  have hHb : backCarry (row2 E L) L i = 1 := by omega
  have hHbn : backCarry (row2 E L) L (i + 1) = 1 := by omega
  have hD9 : row3 E L i = 9 := by omega
  exact ⟨hE9, hF9, hH9, hD9, hHb, hEl, hEb, hFl, hFb, hHl, hHbn⟩

/-- The one remaining reflected allocation after the saved local
closing ports forces the SAME A/B/G/Y/Z next coefficients.
The next reflected A and G bits remain free and bounded. -/
theorem closing_zero_zero_exit_survivor
    (A B G E Y Z : Nat → Nat) (V U k : Nat)
    (hC : CoupledRows A B G E V U)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hYng : carry Y V = 0)
    (hYA : ∀ i, i < V → nextColumns Y V i = A i)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hk : 2 ≤ k) (hHalf : 2 * k < U + 1)
    (hCut : AncestralClosingCut A B Y Z V U (k + 1))
    (hGprev : G k = 5) (hGl : carry G (k + 1) = 0)
    (hGb : backCarry G U (k + 1) = 0)
    (hTerm : ZeroZeroExitCut E (U + 1) (k + 1)) :
    ReflectedNineWordStep E (U + 1) (k + 1) ∧
    A (k + 1) = 2 ∧ B (k + 1) = 2 ∧ G (k + 1) = 4 ∧
    Y (k + 1) = 10 ∧ Z (k + 1) = 15 ∧
    carry Y (k + 1 + 1) = 1 ∧ backCarry Y V (k + 1 + 1) = 1 ∧
    carry Z (k + 1 + 1) = 1 ∧ backCarry Z V (k + 1 + 1) = 0 ∧
    carry A (k + 1 + 1) = 0 ∧
    carry B (k + 1 + 1) = 0 ∧ backCarry B U (k + 1 + 1) = 0 ∧
    carry G (k + 1 + 1) = 0 ∧
    backCarry A V (k + 1 + 1) ≤ 1 ∧ backCarry G U (k + 1 + 1) ≤ 1 := by
  let c := k + 1
  have hwidth := hC.width
  have hc0 : 0 < c := by dsimp [c]; omega
  have hcU : c < U := by dsimp [c]; omega
  have hcVle : c ≤ V := by dsimp [c]; omega
  have hcNe : c ≠ V := by
    intro heq
    have hZero : carry A c = 0 := hCut.incoming_low
    have hGrowth := hC.incoming_growing
    rw [heq] at hZero
    omega
  have hcV : c < V := by omega
  have hgm : G (c - 1) = 5 := by simpa only [c, Nat.add_sub_cancel] using hGprev
  have gr := backward G U c hC.outgoing.middle_admissible hcU
  rw [hGb] at gr
  have gqB := quotient_bounds (G c + backCarry G U (c + 1)) 0 gr
  have hG9 : G c ≤ 9 := by omega
  have hGln : carry G (c + 1) = 0 := by
    change (G c + carry G c) / 10 = 0
    rw [hGl, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have hGbp : backCarry G U (c - 1) = 0 := by
    have h := backward G U (c - 1) hC.outgoing.middle_admissible (by omega)
    have idx : c - 1 + 1 = c := by omega
    have hGbc : backCarry G U c = 0 := hGb
    simpa only [idx, hgm, hGbc, Nat.reduceAdd, Nat.reduceDiv] using h
  have ge := growing G E U c hC.outgoing.middle_admissible
    hC.outgoing.middle_growing hC.outgoing.middle_columns hc0 hcU
  rw [hGln, hGbp, hgm, hGl, hGb] at ge
  have hPositive : 5 ≤ E c := by omega
  have hStep := positive_zero_zero_cut_forces_nine E (U + 1) c hC.final_low
    (by omega) hTerm hPositive
  have hE9 := hStep.source_value
  have hG4 : G c = 4 := by omega
  have br := backward B U c hC.outgoing.source_admissible hcU
  rw [hCut.source_back] at br
  have brB := quotient_bounds (B c + backCarry B U (c + 1)) 0 br
  have hB9 : B c ≤ 9 := by omega
  have hBln : carry B (c + 1) = 0 := by
    change (B c + carry B c) / 10 = 0
    rw [hCut.source_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have be := nongrowing B G U c hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns hcU
  rw [hG4, hBln, hCut.source_back, hCut.source_low] at be
  have bb1 := backCarry_bounded B U (c + 1) hC.outgoing.source_admissible.2.2.1
  have hB2 : B c = 2 := by omega
  have hBbn : backCarry B U (c + 1) = 0 := by omega
  have ar := backward A V c hC.incoming_admissible hcV
  rw [hCut.incoming_back] at ar
  have arB := quotient_bounds (A c + backCarry A V (c + 1)) 0 ar
  have hA9 : A c ≤ 9 := by omega
  have hAln : carry A (c + 1) = 0 := by
    change (A c + carry A c) / 10 = 0
    rw [hCut.incoming_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have hAbp : backCarry A V (c - 1) = 0 := by
    have h := backward A V (c - 1) hC.incoming_admissible (by omega)
    have idx : c - 1 + 1 = c := by omega
    have hAprev : A (c - 1) = 0 := hCut.previous_incoming
    have hAbc : backCarry A V c = 0 := hCut.incoming_back
    simpa only [idx, hAprev, hAbc, Nat.reduceAdd, Nat.reduceDiv] using h
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ae := growing A B V c hC.incoming_admissible hC.incoming_growing
    hMap hc0 hcV
  rw [hB2, hAln, hAbp, hCut.previous_incoming,
    hCut.incoming_low, hCut.incoming_back] at ae
  have hA2 : A c = 2 := by omega
  have yr := backward Y V c hY hcV
  rw [hCut.earlier_back] at yr
  have yrB := quotient_bounds (Y c + backCarry Y V (c + 1)) 1 yr
  have yb := backCarry_bounded Y V (c + 1) hY.2.2.1
  have yUpper := hY.2.2.1 c hcV
  have yq : carry Y (c + 1) = (Y c + 1) / 10 := by
    change (Y c + carry Y c) / 10 = (Y c + 1) / 10
    rw [hCut.earlier_low]
  have yqB := quotient_bounds (Y c + 1) (carry Y (c + 1)) yq
  have hYln : carry Y (c + 1) = 1 := by omega
  have ye := nongrowing Y A V c hY hYng hYA hcV
  rw [hA2, hYln, hCut.earlier_back, hCut.earlier_low] at ye
  have hY10 : Y c = 10 := by omega
  have hYbn : backCarry Y V (c + 1) = 1 := by omega
  have zr := backward Z V c hZ hcV
  rw [hCut.oldest_back] at zr
  have zrB := quotient_bounds (Z c + backCarry Z V (c + 1)) 1 zr
  have zb := backCarry_bounded Z V (c + 1) hZ.2.2.1
  have zUpper := hZ.2.2.1 c hcV
  have zq : carry Z (c + 1) = Z c / 10 := by
    change (Z c + carry Z c) / 10 = Z c / 10
    rw [hCut.oldest_low, Nat.add_zero]
  have zqB := quotient_bounds (Z c) (carry Z (c + 1)) zq
  have zBit := carry_bounded Z V hZ.2.2.1 (c + 1) (by omega)
  have bal := hBalance c hcV
  rw [hA2, hYln, hCut.earlier_back, hCut.oldest_back,
    hCut.earlier_low, hYbn, hCut.oldest_low] at bal
  have hZln : carry Z (c + 1) = 1 := by omega
  have hZ15 : Z c = 15 := by omega
  have hZbn : backCarry Z V (c + 1) = 0 := by omega
  exact ⟨hStep, hA2, hB2, hG4, hY10, hZ15, hYln, hYbn, hZln, hZbn,
    hAln, hBln, hBbn, hGln,
    backCarry_bounded A V (c + 1) hC.incoming_admissible.2.2.1,
    backCarry_bounded G U (c + 1) hC.outgoing.middle_admissible.2.2.1⟩

/-- The retained arbitrary A-nine prefix cannot contain Z=15.
This uses the literal two-NG balance, not a fixed prefix census. -/
theorem incoming_nine_excludes_oldest_fifteen (A Y Z : Nat → Nat) (V i : Nat)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance :
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hi : i < V) (hNine : A i = 9) :
    Z i ≠ 15 := by
  intro h15
  have yl := carry_bounded Y V hY.2.2.1 i (by omega)
  have yb := backCarry_bounded Y V (i + 1) hY.2.2.1
  have zl := carry_bounded Z V hZ.2.2.1 i (by omega)
  have zb := backCarry_bounded Z V (i + 1) hZ.2.2.1
  have h := hBalance
  rw [hNine, h15] at h
  omega

/-- A first occurrence of an odd SAME oldest coefficient is strictly
left of its reflected mate. The preceding A-nine interval is arbitrary. -/
theorem closing_fifteen_after_nine_prefix_is_left
    (A Y Z : Nat → Nat) (V j : Nat)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hj : 3 ≤ j) (hInside : j + 3 < V)
    (h0 : Z 0 = 3) (h1 : Z 1 = 12)
    (h2 : Z 2 = 4 ∨ Z 2 = 9 ∨ Z 2 = 6)
    (hPrefix : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hTail : Z j = 6 ∧ Z (j + 1) = 5 ∧ Z (j + 2) = 4)
    (hCurrent : Z (j + 3) = 15) :
    2 * (j + 3) + 2 ≤ V := by
  have hBefore : ∀ i, i < j + 3 → Z i ≠ 15 := by
    intro i hi
    by_cases hi0 : i = 0
    · simpa only [hi0, h0] using (by decide : (3 : Nat) ≠ 15)
    by_cases hi1 : i = 1
    · simpa only [hi1, h1] using (by decide : (12 : Nat) ≠ 15)
    by_cases hi2 : i = 2
    · rcases h2 with h4 | h9 | h6
      all_goals simpa only [hi2] using (show Z 2 ≠ 15 by omega)
    by_cases hp : i < j
    · exact incoming_nine_excludes_oldest_fifteen A Y Z V i hY hZ
        (hBalance i (by omega)) (by omega) (hPrefix i (by omega) hp)
    · have hc : i = j ∨ i = j + 1 ∨ i = j + 2 := by omega
      rcases hc with rfl | rfl | rfl
      · have h := hTail.1; omega
      · have h := hTail.2.1; omega
      · have h := hTail.2.2; omega
  have hSym := hZ.2.2.2.1 (j + 3) hInside
  have hReflected : Z (V - 1 - (j + 3)) = 15 := by omega
  have hNotBefore : j + 3 ≤ V - 1 - (j + 3) := by
    by_cases h : V - 1 - (j + 3) < j + 3
    · exact False.elim ((hBefore _ h) hReflected)
    · omega
  have hNotCentre : j + 3 ≠ V - 1 - (j + 3) := by
    intro h
    have hp := hZ.2.2.2.2 (j + 3) hInside h
    rw [hCurrent] at hp
    omega
  omega

/-- The original half-width bound and the retained growing-A/zero-cut
conditions supply the strict interior index. No caller room premise
is added to this SAME-frame application. -/
theorem closing_fifteen_left_from_frame
    (A B G E Y Z : Nat → Nat) (V U j : Nat)
    (hC : CoupledRows A B G E V U)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hj : 3 ≤ j) (hHalf : 2 * (j + 2) < U + 1)
    (hCut : AncestralClosingCut A B Y Z V U (j + 3))
    (h0 : Z 0 = 3) (h1 : Z 1 = 12)
    (h2 : Z 2 = 4 ∨ Z 2 = 9 ∨ Z 2 = 6)
    (hPrefix : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hTail : Z j = 6 ∧ Z (j + 1) = 5 ∧ Z (j + 2) = 4)
    (hCurrent : Z (j + 3) = 15) :
    2 * (j + 3) + 2 ≤ V := by
  have hWidth := hC.width
  have hLe : j + 3 ≤ V := by omega
  have hNe : j + 3 ≠ V := by
    intro heq
    have hz := hCut.incoming_low
    have hg := hC.incoming_growing
    rw [heq] at hz
    omega
  have hInside : j + 3 < V := by omega
  exact closing_fifteen_after_nine_prefix_is_left A Y Z V j hY hZ hBalance
    hj hInside h0 h1 h2 hPrefix hTail hCurrent

#print axioms positive_zero_zero_cut_forces_nine
#print axioms closing_zero_zero_exit_survivor
#print axioms incoming_nine_excludes_oldest_fifteen
#print axioms closing_fifteen_after_nine_prefix_is_left
#print axioms closing_fifteen_left_from_frame

end Direct196Nongrowth.KFourUnitFourReflectedExitCore
