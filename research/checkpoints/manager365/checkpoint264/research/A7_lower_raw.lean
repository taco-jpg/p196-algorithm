import P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore
import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore

/-!
The SAME A7/E5 departure uses its actual downstream rows and final-low
word. No later band is assumed. Both reflected G ports are retained.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hng : carry q L = 0)
    (hm : ∀ n, n < L → nextColumns q L n = r n) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hng
  rw [hm i hi] at h
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ n, n < L + 1 → nextColumns q L n = r n)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  rw [hm i (by omega)] at h
  have idx : L - (i - 1) = L - i + 1 := by omega
  simpa only [backCarry, idx] using h

private theorem low_rows (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hF : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hH : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hF
  exact ⟨hF, hH⟩

def FiveOutputPhase (q : Nat → Nat) (L i : Nat) : Prop :=
  carry q i = 0 ∧ carry (row1 q L) i = 1 ∧
    carry (row2 q L) i = 0

/-- A genuine coefficient five fixes the next three forward carries.
The middle current carry is bounded from the actual row, not assumed. -/
theorem five_output_phase
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hLow : carry q i = 0) (hSecond : carry (row2 q L) i = 0)
    (hFive : q i = 5) :
    FiveOutputPhase q L (i + 1) ∧
      row1 q L i = 10 + backCarry q L (i + 1) ∧
      row2 q L i = 2 * backCarry q L (i + 1) +
        carry (row1 q L) i + backCarry (row1 q L) L (i + 1) ∧
      row2 q L i ≤ 4 := by
  obtain ⟨hF, _⟩ := low_rows q L hC
  have qb := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fb := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have flb := carry_bounded (row1 q L) L hF.2.2.1 i (by omega)
  have ql : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hFive, hLow]
  have qr := backward q L i hC.admissible hi
  rw [hFive] at qr
  have qback : backCarry q L i = 0 := by omega
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  rw [hFive, hLow, ql, qback] at qe
  have fv : row1 q L i = 10 + backCarry q L (i + 1) := by omega
  have fl : carry (row1 q L) (i + 1) = 1 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = 1
    omega
  have fr := backward (row1 q L) L i hF hi
  have fback : backCarry (row1 q L) L i = 1 := by omega
  have fe := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  rw [fl, fback] at fe
  have hv : row2 q L i = 2 * backCarry q L (i + 1) +
      carry (row1 q L) i + backCarry (row1 q L) L (i + 1) := by omega
  have hupper : row2 q L i ≤ 4 := by omega
  have hl : carry (row2 q L) (i + 1) = 0 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 0
    rw [hSecond, Nat.add_zero]
    omega
  exact ⟨⟨ql, fl, hl⟩, fv, hv, hupper⟩

/-- The final-low column constrains the true reflected E port at
thirteen and at four/fourteen in the actual forward phase0/1/0. -/
theorem five_phase_reflected_restrictions
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hPhase : FiveOutputPhase q L i) :
    (q i = 13 →
      backCarry q L (i + 1) = 0 ∧ row1 q L i = 6 ∧
      13 ≤ row2 q L i ∧ row2 q L i ≤ 14 ∧
      carry (row1 q L) (i + 1) = 0 ∧ carry (row2 q L) (i + 1) = 1) ∧
    ((q i = 4 ∨ q i = 14) →
      backCarry q L (i + 1) = 1 ∧ row1 q L i = 9 ∧
      (row2 q L i = 0 ∨ row2 q L i = 9) ∧
      carry (row1 q L) (i + 1) = 1 ∧ carry (row2 q L) (i + 1) = 0) := by
  obtain ⟨hF, hH⟩ := low_rows q L hC
  rcases hPhase with ⟨qLow, fLow, hLow⟩
  have qb := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fb := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have hb := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
  have qr := backward q L i hC.admissible hi
  have fr := backward (row1 q L) L i hF hi
  have hr := backward (row2 q L) L i hH hi
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  have fe := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  have he := nongrowing (row2 q L) (row3 q L) L i hH
    hC.second_nongrowing (by intro n _hn; rfl) hi
  have ql : carry q (i + 1) = q i / 10 := by
    change (q i + carry q i) / 10 = q i / 10
    rw [qLow, Nat.add_zero]
  have fl : carry (row1 q L) (i + 1) = (row1 q L i + 1) / 10 := by
    change (row1 q L i + carry (row1 q L) i) / 10 =
      (row1 q L i + 1) / 10
    rw [fLow]
  have hl : carry (row2 q L) (i + 1) = row2 q L i / 10 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = row2 q L i / 10
    rw [hLow, Nat.add_zero]
  have hFinal := hC.whole_low i hi
  have hBound := hH.2.2.1 i hi
  have hFourteen : row2 q L i ≤ 14 := by
    by_cases h : row2 q L i ≤ 14
    · exact h
    · have hAfter : carry (row2 q L) (i + 1) = 1 := by omega
      have hBack : backCarry (row2 q L) L i = 1 := by omega
      rw [hAfter, hBack, hLow] at he
      omega
  constructor
  · intro h13
    have qAfter : carry q (i + 1) = 1 := by omega
    have qBack : backCarry q L i = 1 := by omega
    have fValue : row1 q L i = 6 + backCarry q L (i + 1) := by
      rw [h13, qLow, qAfter, qBack] at qe
      omega
    have fAfter : carry (row1 q L) (i + 1) = 0 := by omega
    have fBack : backCarry (row1 q L) L i = 0 := by omega
    have qInner : backCarry q L (i + 1) = 0 := by
      rw [fAfter, fBack, fLow] at fe
      omega
    have fSix : row1 q L i = 6 := by omega
    have hRange : 13 ≤ row2 q L i ∧ row2 q L i ≤ 14 := by
      rw [fAfter, fBack, fLow] at fe
      omega
    exact ⟨qInner, fSix, hRange.1, hRange.2, fAfter, by omega⟩
  · intro hValue
    have fValue : row1 q L i = 8 + backCarry q L (i + 1) := by
      rcases hValue with h4 | h14
      · have qAfter : carry q (i + 1) = 0 := by omega
        have qBack : backCarry q L i = 0 := by omega
        rw [h4, qLow, qAfter, qBack] at qe
        omega
      · have qAfter : carry q (i + 1) = 1 := by omega
        have qBack : backCarry q L i = 1 := by omega
        rw [h14, qLow, qAfter, qBack] at qe
        omega
    have qInner : backCarry q L (i + 1) = 1 := by
      by_cases hOne : backCarry q L (i + 1) = 1
      · exact hOne
      · have hZero : backCarry q L (i + 1) = 0 := by omega
        have fEight : row1 q L i = 8 := by omega
        have fAfter : carry (row1 q L) (i + 1) = 0 := by omega
        have fBack : backCarry (row1 q L) L i = 0 := by omega
        rw [fEight, fAfter, fBack, fLow] at fe
        omega
    have fNine : row1 q L i = 9 := by omega
    have fAfter : carry (row1 q L) (i + 1) = 1 := by omega
    have hCases : row2 q L i = 0 ∨ row2 q L i = 9 := by
      by_cases hZero : backCarry (row1 q L) L (i + 1) = 0
      · have fBack : backCarry (row1 q L) L i = 0 := by omega
        rw [fNine, fAfter, fBack, fLow, hZero] at fe
        exact Or.inr (by omega)
      · have hOne : backCarry (row1 q L) L (i + 1) = 1 := by omega
        have fBack : backCarry (row1 q L) L i = 1 := by omega
        rw [fNine, fAfter, fBack, fLow, hOne] at fe
        exact Or.inl (by omega)
    have hAfter : carry (row2 q L) (i + 1) = 0 := by
      rcases hCases with h0 | h9 <;> omega
    exact ⟨qInner, fNine, hCases, fAfter, hAfter⟩

/-- Starting from the retained middle-nine cut, the first departure is
strictly before the SAME supplied high endpoint. No band is a premise. -/
theorem middle_nine_before_same_high
    (B G E : Nat → Nat) (U a k : Nat)
    (hC : SameEdges B G E U) (ha : 0 < a) (hak : a ≤ k)
    (hk : k < U) (hs : MiddleNineCut G U a) (hHigh : 10 ≤ E k) :
    ∃ s, a ≤ s ∧ s < k ∧ MiddleNineCut G U s ∧
      MiddleNineExit B G E U s ∧
      (∀ n, a ≤ n → n < s →
        G n = 9 ∧ E n = 0 ∧ MiddleNineCut G U n ∧
        SourcePhaseCell (carry B n) (backCarry B U n) (B n)
          (carry B (n + 1)) (backCarry B U (n + 1))) := by
  have walk : ∀ n a, 0 < a → a + n = k → MiddleNineCut G U a →
      ∃ s, a ≤ s ∧ s < k ∧ MiddleNineCut G U s ∧
        MiddleNineExit B G E U s ∧
        (∀ r, a ≤ r → r < s →
          G r = 9 ∧ E r = 0 ∧ MiddleNineCut G U r ∧
          SourcePhaseCell (carry B r) (backCarry B U r) (B r)
            (carry B (r + 1)) (backCarry B U (r + 1))) := by
    intro n
    induction n with
    | zero =>
        intro b hb hbk hCut
        have heq : b = k := by omega
        by_cases hNine : G b = 9
        · have step := middle_nine_continue B G E U b hC hb (by omega) hCut hNine
          have eZero := step.2.1
          rw [heq] at eZero
          omega
        · have step := middle_nine_depart B G E U b hC hb (by omega) hCut hNine
          have eSmall := step.output_upper
          rw [heq] at eSmall
          omega
    | succ n ih =>
        intro b hb hbk hCut
        by_cases hNine : G b = 9
        · have step := middle_nine_continue B G E U b hC hb (by omega) hCut hNine
          obtain ⟨s, hbs, hsk, hAt, hExit, hBand⟩ :=
            ih (b + 1) (by omega) (by omega) step.1
          refine ⟨s, by omega, hsk, hAt, hExit, ?_⟩
          intro r hbr hrs
          by_cases hr : r = b
          · subst r
            exact ⟨hNine, step.2.1, hCut, step.2.2⟩
          · exact hBand r (by omega) hrs
        · have step := middle_nine_depart B G E U b hC hb (by omega) hCut hNine
          exact ⟨b, Nat.le_refl b, by omega, hCut, step,
            by intro r hbr hrb; omega⟩
  exact walk (k - a) a ha (by omega) hs

/-- The other reflected G orientation. It is not a MiddleNineCut and
must not be silently merged with that predicate. -/
def LowerMiddleNineCut (G E : Nat → Nat) (U i : Nat) : Prop :=
  G (i - 1) = 9 ∧ carry G i = 1 ∧ backCarry G U i = 0 ∧
    carry E i = 0 ∧ backCarry E (U + 1) i = 1

private theorem lower_middle_step
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hE : Admissible (U + 1) E)
    (hg : carry G U = 1)
    (hm : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi0 : 0 < i) (hi : i < U) (hs : LowerMiddleNineCut G E U i) :
    (G i = 9 → E i = 9 ∧ LowerMiddleNineCut G E U (i + 1)) ∧
    (G i ≠ 9 → G i ≤ 8 ∧ E i = G i + 10) := by
  rcases hs with ⟨hPrevious, hLow, hBack, hELow, hEBack⟩
  have gInner := backCarry_bounded G U (i + 1) hG.2.2.1
  have eInner := backCarry_bounded E (U + 1) (i + 1) hE.2.2.1
  have gr := backward G U i hG hi
  rw [hBack] at gr
  have gSmall : G i ≤ 9 := by omega
  have previous := backward G U (i - 1) hG (by omega)
  have prevIndex : i - 1 + 1 = i := by omega
  rw [prevIndex, hPrevious, hBack] at previous
  have previousBack : backCarry G U (i - 1) = 0 := by omega
  have ge := growing G E U i hG hg hm hi0 hi
  rw [hPrevious, hLow, hBack, previousBack] at ge
  constructor
  · intro hNine
    have gAfter : carry G (i + 1) = 1 := by
      change (G i + carry G i) / 10 = 1
      rw [hNine, hLow]
    have gBackAfter : backCarry G U (i + 1) = 0 := by omega
    have eNine : E i = 9 := by omega
    have eAfter : carry E (i + 1) = 0 := by
      change (E i + carry E i) / 10 = 0
      rw [eNine, hELow]
    have er := backward E (U + 1) i hE (by omega)
    rw [eNine, hEBack] at er
    have eBackAfter : backCarry E (U + 1) (i + 1) = 1 := by omega
    refine ⟨eNine, ?_, gAfter, gBackAfter, eAfter, eBackAfter⟩
    simpa only [Nat.add_sub_cancel] using hNine
  · intro hNot
    have gEight : G i ≤ 8 := by omega
    have gAfter : carry G (i + 1) = 0 := by
      change (G i + carry G i) / 10 = 0
      rw [hLow]
      omega
    exact ⟨gEight, by omega⟩

/-- The retained lower orientation either propagates actual G9/E9 or
reaches its first actual G≤8/E≥10 cell by the SAME k, including s=k. -/
theorem lower_middle_before_same_high
    (G E : Nat → Nat) (U a k : Nat)
    (hG : Admissible U G) (hE : Admissible (U + 1) E)
    (hg : carry G U = 1)
    (hm : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (ha : 0 < a) (hak : a ≤ k) (hk : k < U)
    (hs : LowerMiddleNineCut G E U a) (hHigh : 10 ≤ E k) :
    ∃ s, a ≤ s ∧ s ≤ k ∧ LowerMiddleNineCut G E U s ∧
      G s ≤ 8 ∧ E s = G s + 10 ∧
      (∀ n, a ≤ n → n < s →
        G n = 9 ∧ E n = 9 ∧ LowerMiddleNineCut G E U n) := by
  have walk : ∀ n a, 0 < a → a + n = k → LowerMiddleNineCut G E U a →
      ∃ s, a ≤ s ∧ s ≤ k ∧ LowerMiddleNineCut G E U s ∧
        G s ≤ 8 ∧ E s = G s + 10 ∧
        (∀ r, a ≤ r → r < s →
          G r = 9 ∧ E r = 9 ∧ LowerMiddleNineCut G E U r) := by
    intro n
    induction n with
    | zero =>
        intro b hb hbk hCut
        have step := lower_middle_step G E U b hG hE hg hm hb (by omega) hCut
        by_cases hNine : G b = 9
        · have eNine := (step.1 hNine).1
          have heq : b = k := by omega
          rw [heq] at eNine
          omega
        · have exit := step.2 hNine
          exact ⟨b, Nat.le_refl b, by omega, hCut, exit.1, exit.2,
            by intro r hbr hrb; omega⟩
    | succ n ih =>
        intro b hb hbk hCut
        have step := lower_middle_step G E U b hG hE hg hm hb (by omega) hCut
        by_cases hNine : G b = 9
        · have next := step.1 hNine
          obtain ⟨s, hbs, hsk, hAt, hSmall, hValue, hBand⟩ :=
            ih (b + 1) (by omega) (by omega) next.2
          refine ⟨s, by omega, hsk, hAt, hSmall, hValue, ?_⟩
          intro r hbr hrs
          by_cases hr : r = b
          · subst r
            exact ⟨hNine, next.1, hCut⟩
          · exact hBand r (by omega) hrs
        · have exit := step.2 hNine
          exact ⟨b, Nat.le_refl b, by omega, hCut, exit.1, exit.2,
            by intro r hbr hrb; omega⟩
  exact walk (k - a) a ha (by omega) hs

def SevenFiveFollowing (A B G E : Nat → Nat) (V U i k : Nat) : Prop :=
  IncomingFollowingCell A B V i ∧ StepPorts B G E U (i + 1) ∧
  G i = 14 ∧ backCarry B U (i + 1) = 0 ∧
  FiveOutputPhase E (U + 1) (i + 1) ∧
  ((B (i + 1) = 8 ∧ (A (i + 1) = 1 ∨ A (i + 1) = 10) ∧
    ((backCarry B U (i + 1 + 1) = 0 ∧ G (i + 1) = 17 ∧ E (i + 1) = 13 ∧
      backCarry E (U + 1) (i + 1 + 1) = 0 ∧ E (i + 1 + 1) ≤ 9 ∧
      (k = i + 1 ∨ i + 3 ≤ k)) ∨
     (backCarry B U (i + 1 + 1) = 1 ∧ G (i + 1) = 18 ∧ E (i + 1) = 14 ∧
      backCarry E (U + 1) (i + 1 + 1) = 1 ∧ 9 ≤ E (i + 1 + 1)))) ∨
   (B (i + 1) = 9 ∧ (A (i + 1) = 2 ∨ A (i + 1) = 11) ∧
    backCarry B U (i + 1 + 1) = 0 ∧ G (i + 1) = 9 ∧
    carry B (i + 1 + 1) = 1 ∧ carry G (i + 1 + 1) = 1 ∧
    ((backCarry G U (i + 1) = 0 ∧ backCarry G U (i + 1 + 1) = 0 ∧
      E (i + 1) = 4 ∧ backCarry E (U + 1) (i + 1 + 1) = 1 ∧
      FiveOutputPhase E (U + 1) (i + 1 + 1) ∧
      LowerMiddleNineCut G E U (i + 1 + 1) ∧
      ∃ s, i + 1 + 1 ≤ s ∧ s ≤ k ∧ 2 * s < U + 1 ∧
        LowerMiddleNineCut G E U s ∧ G s ≤ 8 ∧ E s = G s + 10 ∧
        row3 E (U + 1) s ≤ 9 ∧
        (∀ n, i + 1 + 1 ≤ n → n < s →
          G n = 9 ∧ E n = 9 ∧ LowerMiddleNineCut G E U n)) ∨
     (backCarry G U (i + 1) = 1 ∧ backCarry G U (i + 1 + 1) = 1 ∧
      E (i + 1) = 5 ∧ FiveOutputPhase E (U + 1) (i + 1 + 1) ∧
      MiddleNineCut G U (i + 1 + 1) ∧
      ∃ s, i + 1 + 1 ≤ s ∧ s < k ∧ 2 * s < U + 1 ∧
        MiddleNineCut G U s ∧ MiddleNineExit B G E U s ∧
        row3 E (U + 1) s ≤ 9 ∧
        (∀ n, i + 1 + 1 ≤ n → n < s →
          G n = 9 ∧ E n = 0 ∧ MiddleNineCut G U n ∧
          SourcePhaseCell (carry B n) (backCarry B U n) (B n)
            (carry B (n + 1)) (backCarry B U (n + 1))))))

private theorem following_step_ports (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U) : StepPorts B G E U i := by
  have idx : U-(i+1)=U-1-i := by omega
  have prev : U-(i-1)=U-i+1 := by omega
  have br := (folded_carry_transition B U i hi hC.source_admissible.2.2.2.1).2
  have gr := (folded_carry_transition G U i hi hC.middle_admissible.2.2.2.1).2
  have bc := next_column_no_overflow B U i hi hC.source_admissible.2.2.2.1
    hC.source_nongrowing
  rw [hC.source_columns i hi] at bc
  have gc := next_column_overflow_interior G U i hi0 hi hC.middle_admissible.2.2.2.1
    hC.middle_growing
  rw [hC.middle_columns i (by omega)] at gc
  refine ⟨hC.source_admissible.2.2.1 i hi,
    carry_bounded B U hC.source_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded B U (i+1) hC.source_admissible.2.2.1,
    hC.middle_admissible.2.2.1 i hi,
    carry_bounded G U hC.middle_admissible.2.2.1 (i+1) (by omega),
    backCarry_bounded G U i hC.middle_admissible.2.2.1,
    backCarry_bounded G U (i+1) hC.middle_admissible.2.2.1,
    rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [backCarry, idx] using br
  · simpa only [backCarry, idx] using bc
  · simpa only [backCarry, idx] using gr
  · simpa only [backCarry, prev] using gc

/-- The true A7/E5 successor retains both reflected G orientations.
The two low-output branches have parameter-uniform continuations to
the SAME k; the high outputs retain their next reflected E constraints. -/
theorem seven_five_following
    (A B G E : Nat → Nat) (V U i k : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hi0 : 0 < i) (hroom : i + 1 < V)
    (hSeven : A i = 7) (hFive : E i = 5) (hPositive : 1 ≤ A (i + 1))
    (hik : i + 1 ≤ k) (hHalf : 2 * k < U + 1) (hHigh : 10 ≤ E k) :
    SevenFiveFollowing A B G E V U i k := by
  have width := hC.width
  have hIn := following_incoming_cell A B G E V U i hC hD hroom
  have hPorts := following_step_ports B G E U (i + 1) hC.outgoing
    (by omega) (by omega)
  have emit := hD.emitted_balance
  rw [hSeven, hFive] at emit
  have bBack : backCarry B U (i + 1) = 0 := by omega
  have gBalance := hD.exit.middle_balance
  have gFourteen : G i = 14 := by omega
  have hPhase := (five_output_phase E (U + 1) i hC.final_low (by omega)
    hD.low_cut.1 hD.low_cut.2.2 hFive).1
  have hRestrictions := five_phase_reflected_restrictions E (U + 1) (i + 1)
    hC.final_low (by omega) hPhase
  have eNextBack := backward E (U + 1) (i + 1 + 1)
    hC.final_low.admissible (by omega)
  have eInnerBound := backCarry_bounded E (U + 1) (i + 1 + 1 + 1)
    hC.final_low.admissible.2.2.1
  have aBound := hIn.coefficient_bound
  have aBackBound := hIn.reflected_bit
  have aInnerBound := hIn.next_reflected_bit
  have aLow := hIn.low_quotient
  have aBack := hIn.reflected_quotient
  have aBalance := hIn.balance
  rw [hSeven] at aBalance
  have aLowBound : carry A (i + 1 + 1) ≤ 1 :=
    carry_bounded A V hC.incoming_admissible.2.2.1 (i + 1 + 1) (by omega)
  have bInnerBound := hPorts.source_next_back_bound
  have bLow := hPorts.source_low
  have bBackEq := hPorts.source_back
  have bg := hPorts.source_balance
  rw [bBack] at bBackEq bg
  rw [hD.exit.source_next_low] at bLow bg
  have bUpper : B (i + 1) ≤ 9 := by omega
  have bCases : B (i + 1) = 8 ∨ B (i + 1) = 9 := by
    by_cases hLow : carry A (i + 1 + 1) = 0
    · omega
    · have hOne : carry A (i + 1 + 1) = 1 := by omega
      have hBack : backCarry A V (i + 1) = 1 := by omega
      omega
  have allocations :
      (B (i + 1) = 8 → A (i + 1) = 1 ∨ A (i + 1) = 10) ∧
      (B (i + 1) = 9 → A (i + 1) = 2 ∨ A (i + 1) = 11) := by
    constructor
    · intro hEight
      by_cases hLow : carry A (i + 1 + 1) = 0
      · exact Or.inl (by omega)
      · have hOne : carry A (i + 1 + 1) = 1 := by omega
        have hBack : backCarry A V (i + 1) = 1 := by omega
        exact Or.inr (by omega)
    · intro hNine
      by_cases hLow : carry A (i + 1 + 1) = 0
      · have hSmall : A (i + 1) ≤ 2 := by omega
        have hBack : backCarry A V (i + 1) = 0 := by omega
        exact Or.inl (by omega)
      · have hOne : carry A (i + 1 + 1) = 1 := by omega
        have hBack : backCarry A V (i + 1) = 1 := by omega
        exact Or.inr (by omega)
  have gInnerBound := hPorts.middle_next_back_bound
  have gBackBound := hPorts.middle_back_bound
  have gLow := hPorts.middle_low
  rw [hD.exit.middle_next_low] at gLow
  have gBackEq := hPorts.middle_back
  have ge := hPorts.middle_balance
  have prevIndex : i + 1 - 1 = i := by omega
  rw [prevIndex, gFourteen, hD.exit.middle_next_low,
    hD.source_cut.middle_back] at ge
  refine ⟨hIn, hPorts, gFourteen, bBack, hPhase, ?_⟩
  rcases bCases with hEight | hNine
  · have bAfter : carry B (i + 1 + 1) = 0 := by omega
    have gValue : G (i + 1) = 17 + backCarry B U (i + 1 + 1) := by omega
    have gAfter : carry G (i + 1 + 1) = 1 := by omega
    have gBack : backCarry G U (i + 1) = 1 := by omega
    have eValue : E (i + 1) = 13 + backCarry B U (i + 1 + 1) := by omega
    refine Or.inl ⟨hEight, allocations.1 hEight, ?_⟩
    by_cases hZero : backCarry B U (i + 1 + 1) = 0
    · have gSeventeen : G (i + 1) = 17 := by omega
      have eThirteen : E (i + 1) = 13 := by omega
      have hRef := hRestrictions.1 eThirteen
      have eSmall : E (i + 1 + 1) ≤ 9 := by
        rw [hRef.1] at eNextBack
        omega
      have hkNot : k ≠ i + 1 + 1 := by
        intro heq
        rw [heq] at hHigh
        omega
      exact Or.inl ⟨hZero, gSeventeen, eThirteen, hRef.1, eSmall, by omega⟩
    · have hOne : backCarry B U (i + 1 + 1) = 1 := by omega
      have gEighteen : G (i + 1) = 18 := by omega
      have eFourteen : E (i + 1) = 14 := by omega
      have hRef := hRestrictions.2 (Or.inr eFourteen)
      have eLarge : 9 ≤ E (i + 1 + 1) := by
        rw [hRef.1] at eNextBack
        omega
      exact Or.inr ⟨hOne, gEighteen, eFourteen, hRef.1, eLarge⟩
  · have bBackAfter : backCarry B U (i + 1 + 1) = 0 := by omega
    have bAfter : carry B (i + 1 + 1) = 1 := by omega
    have gNine : G (i + 1) = 9 := by omega
    have gAfter : carry G (i + 1 + 1) = 1 := by omega
    have gBackSame : backCarry G U (i + 1) =
        backCarry G U (i + 1 + 1) := by omega
    have eValue : E (i + 1) = 4 + backCarry G U (i + 1) := by omega
    refine Or.inr ⟨hNine, allocations.2 hNine, bBackAfter, gNine,
      bAfter, gAfter, ?_⟩
    by_cases hZero : backCarry G U (i + 1) = 0
    · have gBackAfter : backCarry G U (i + 1 + 1) = 0 := by omega
      have eFour : E (i + 1) = 4 := by omega
      have hRef := hRestrictions.2 (Or.inl eFour)
      have eAfter : carry E (i + 1 + 1) = 0 := by
        change (E (i + 1) + carry E (i + 1)) / 10 = 0
        rw [eFour, hPhase.1]
      have hAfter : FiveOutputPhase E (U + 1) (i + 1 + 1) :=
        ⟨eAfter, hRef.2.2.2.1, hRef.2.2.2.2⟩
      have hCut : LowerMiddleNineCut G E U (i + 1 + 1) := by
        refine ⟨?_, gAfter, gBackAfter, eAfter, hRef.1⟩
        simpa only [Nat.add_sub_cancel] using gNine
      have hBefore : i + 1 + 1 ≤ k := by
        by_cases heq : k = i + 1
        · rw [heq] at hHigh
          omega
        · omega
      obtain ⟨s, hs, hsk, hAt, hSmall, hOutput, hBand⟩ :=
        lower_middle_before_same_high G E U (i + 1 + 1) k
          hC.outgoing.middle_admissible hC.final_low.admissible
          hC.outgoing.middle_growing hC.outgoing.middle_columns
          (by omega) hBefore (by omega) hCut hHigh
      exact Or.inl ⟨hZero, gBackAfter, eFour, hRef.1, hAfter, hCut,
        s, hs, hsk, by omega, hAt, hSmall, hOutput,
        hC.final_low.whole_low s (by omega), hBand⟩
    · have hOne : backCarry G U (i + 1) = 1 := by omega
      have gBackAfter : backCarry G U (i + 1 + 1) = 1 := by omega
      have eFive : E (i + 1) = 5 := by omega
      have hAfter := (five_output_phase E (U + 1) (i + 1)
        hC.final_low (by omega) hPhase.1 hPhase.2.2 eFive).1
      have hCut : MiddleNineCut G U (i + 1 + 1) := by
        refine ⟨gAfter, gBackAfter, ?_⟩
        simpa only [Nat.add_sub_cancel] using gNine
      have hBefore : i + 1 + 1 ≤ k := by
        by_cases heq : k = i + 1
        · rw [heq] at hHigh
          omega
        · omega
      obtain ⟨s, hs, hsk, hAt, hExit, hBand⟩ :=
        middle_nine_before_same_high B G E U (i + 1 + 1) k hC.outgoing
          (by omega) hBefore (by omega) hCut hHigh
      exact Or.inr ⟨hOne, gBackAfter, eFive, hAfter, hCut,
        s, hs, hsk, by omega, hAt, hExit,
        hC.final_low.whole_low s (by omega), hBand⟩

/- The two column5 continuations are kept separate. This first
actual-row lemma rejects the B5=9/A5=7 continuation at column6. -/
private theorem lower_nine_seven_blocked
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ5 : Q 5 = 9) (hQL6 : carry Q 6 = 0)
    (hQB5 : backCarry Q K 5 = 1)
    (hZB6 : backCarry Z (K + 1) 6 = 1) (hZL6 : carry Z 6 = 1)
    (hYL6 : carry Y 6 = 0) (hYB6 : backCarry Y (K + 1) 6 = 0)
    (hA5 : A 5 = 7) (hAL6 : carry A 6 = 0)
    (hAB5 : backCarry A (K + 1) 5 = 0)
    (hBL6 : carry B 6 = 1) (hBB6 : backCarry B U 6 = 0)
    (hGB6 : backCarry G U 6 = 0) : False := by
  have width := hC.width
  have hAB : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have qb6 := backCarry_bounded Q K 6 hR.w_admissible.2.2.1
  have q5back := backward Q K 5 hR.w_admissible (by omega)
  change backCarry Q K 5 = (Q 5 + backCarry Q K 6) / 10 at q5back
  rw [hQ5, hQB5] at q5back
  have qBack6 : backCarry Q K 6 = 1 := by omega
  have qBound := hR.w_admissible.2.2.1 6 (by omega)
  have qLow7 : carry Q 7 = Q 6 / 10 := by
    change (Q 6 + carry Q 6) / 10 = Q 6 / 10
    rw [hQL6, Nat.add_zero]
  have zInner := backCarry_bounded Z (K + 1) 7 hR.z_admissible.2.2.1
  have zBack := backward Z (K + 1) 6 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 6 =
    (Z 6 + backCarry Z (K + 1) 7) / 10 at zBack
  rw [hZB6] at zBack
  have zLower : 9 ≤ Z 6 := by omega
  have qz := growing Q Z K 6 hR.w_admissible hR.w_growth
    hR.wz_columns (by decide) (by omega)
  change Z 6 + 10 * (carry Q 7 + backCarry Q K 5) =
    Q 6 + Q 5 + carry Q 6 + backCarry Q K 6 at qz
  rw [hQB5, hQ5, hQL6, qBack6] at qz
  have qAfter : carry Q 7 = 0 := by
    by_cases hZero : carry Q 7 = 0
    · exact hZero
    · have hOne : 1 ≤ carry Q 7 := by omega
      omega
  have qNine : Q 6 = 9 := by omega
  have zNine : Z 6 = 9 := by omega
  have zBack7 : backCarry Z (K + 1) 7 = 1 := by omega
  have zAfter : carry Z 7 = 1 := by
    change (Z 6 + carry Z 6) / 10 = 1
    rw [zNine, hZL6]
  have zy := nongrowing Z Y (K + 1) 6 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 6 + 10 * (carry Z 7 + backCarry Z (K + 1) 6) =
    2 * Z 6 + carry Z 6 + backCarry Z (K + 1) 7 at zy
  rw [zAfter, hZB6, zNine, hZL6, zBack7] at zy
  have yZero : Y 6 = 0 := by omega
  have yAfter : carry Y 7 = 0 := by
    change (Y 6 + carry Y 6) / 10 = 0
    rw [yZero, hYL6]
  have yInner := backCarry_bounded Y (K + 1) 7 hR.y_admissible.2.2.1
  have ya := nongrowing Y A (K + 1) 6 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 6 + 10 * (carry Y 7 + backCarry Y (K + 1) 6) =
    2 * Y 6 + carry Y 6 + backCarry Y (K + 1) 7 at ya
  rw [yAfter, hYB6, yZero, hYL6] at ya
  have aSmall : A 6 ≤ 1 := by omega
  have aAfter : carry A 7 = 0 := by
    change (A 6 + carry A 6) / 10 = 0
    rw [hAL6, Nat.add_zero]
    omega
  have aInner := backCarry_bounded A (K + 1) 7 hR.a_admissible.2.2.1
  have aBack := backward A (K + 1) 6 hR.a_admissible (by omega)
  change backCarry A (K + 1) 6 =
    (A 6 + backCarry A (K + 1) 7) / 10 at aBack
  have aBack6 : backCarry A (K + 1) 6 = 0 := by omega
  have ab := growing A B (K + 1) 6 hC.incoming_admissible
    hC.incoming_growing hAB (by decide) (by omega)
  change B 6 + 10 * (carry A 7 + backCarry A (K + 1) 5) =
    A 6 + A 5 + carry A 6 + backCarry A (K + 1) 6 at ab
  rw [aAfter, hAB5, hA5, hAL6, aBack6] at ab
  have bRange : 7 ≤ B 6 ∧ B 6 ≤ 8 := by omega
  have bAfter : carry B 7 = 0 := by
    change (B 6 + carry B 6) / 10 = 0
    rw [hBL6]
    omega
  have bg := nongrowing B G U 6 hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  change G 6 + 10 * (carry B 7 + backCarry B U 6) =
    2 * B 6 + carry B 6 + backCarry B U 7 at bg
  rw [bAfter, hBB6, hBL6] at bg
  have gInner := backCarry_bounded G U 7 hC.outgoing.middle_admissible.2.2.1
  have gBack := backward G U 6 hC.outgoing.middle_admissible (by omega)
  change backCarry G U 6 = (G 6 + backCarry G U 7) / 10 at gBack
  rw [hGB6] at gBack
  omega

/- The B5=4/A5=2 continuation is a separate actual-row case.
It is not merged with the B5=9/A5=7 case above. -/
private theorem lower_four_two_blocked
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ5 : (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1))
    (hZB6 : backCarry Z (K + 1) 6 = 0) (hZL6 : carry Z 6 = 1)
    (hYL6 : carry Y 6 = 0) (hYB6 : backCarry Y (K + 1) 6 = 1)
    (hA5 : A 5 = 2) (hAL6 : carry A 6 = 0)
    (hAB5 : backCarry A (K + 1) 5 = 0)
    (hBL6 : carry B 6 = 0) (hBB6 : backCarry B U 6 = 0)
    (hGB6 : backCarry G U 6 = 0) : False := by
  have width := hC.width
  have hAB : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have qPrevious : Q 5 + carry Q 6 = 9 + 10 * backCarry Q K 5 := by
    rcases hQ5 with h | h <;> rcases h with ⟨hq, hc, hb⟩ <;> omega
  have qBound := hR.w_admissible.2.2.1 6 (by omega)
  have qCurrent := carry_bounded Q K hR.w_admissible.2.2.1 6 (by omega)
  have qBackBound := backCarry_bounded Q K 6 hR.w_admissible.2.2.1
  have qInner := backCarry_bounded Q K 7 hR.w_admissible.2.2.1
  have qLow7 : carry Q 7 = (Q 6 + carry Q 6) / 10 := rfl
  have qBack := backward Q K 6 hR.w_admissible (by omega)
  change backCarry Q K 6 = (Q 6 + backCarry Q K 7) / 10 at qBack
  have zInner := backCarry_bounded Z (K + 1) 7 hR.z_admissible.2.2.1
  have zBack := backward Z (K + 1) 6 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 6 =
    (Z 6 + backCarry Z (K + 1) 7) / 10 at zBack
  rw [hZB6] at zBack
  have zSmall : Z 6 ≤ 9 := by omega
  have qz := growing Q Z K 6 hR.w_admissible hR.w_growth
    hR.wz_columns (by decide) (by omega)
  change Z 6 + 10 * (carry Q 7 + backCarry Q K 5) =
    Q 6 + Q 5 + carry Q 6 + backCarry Q K 6 at qz
  have qzReduced : Z 6 + 10 * carry Q 7 = Q 6 + 9 + backCarry Q K 6 := by
    omega
  have zCases : Z 6 = 8 ∨ Z 6 = 9 := by
    by_cases hSmall : Q 6 ≤ 8
    · have hb : backCarry Q K 6 = 0 := by omega
      have hc : carry Q 7 = 0 := by omega
      exact Or.inr (by omega)
    · by_cases hNine : Q 6 = 9
      · have hc : carry Q 7 = 1 := by
          by_cases hZero : carry Q 7 = 0
          · omega
          · omega
        omega
      · have hLarge : 10 ≤ Q 6 := by omega
        have hb : backCarry Q K 6 = 1 := by omega
        have hc : carry Q 7 = 1 := by omega
        omega
  have zy := nongrowing Z Y (K + 1) 6 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 6 + 10 * (carry Z 7 + backCarry Z (K + 1) 6) =
    2 * Z 6 + carry Z 6 + backCarry Z (K + 1) 7 at zy
  have yInner := backCarry_bounded Y (K + 1) 7 hR.y_admissible.2.2.1
  have yBack := backward Y (K + 1) 6 hR.y_admissible (by omega)
  change backCarry Y (K + 1) 6 =
    (Y 6 + backCarry Y (K + 1) 7) / 10 at yBack
  have ya := nongrowing Y A (K + 1) 6 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 6 + 10 * (carry Y 7 + backCarry Y (K + 1) 6) =
    2 * Y 6 + carry Y 6 + backCarry Y (K + 1) 7 at ya
  have aCases : A 6 = 9 ∨ 14 ≤ A 6 := by
    rcases zCases with hEight | hNine
    · have zAfter : carry Z 7 = 0 := by
        change (Z 6 + carry Z 6) / 10 = 0
        rw [hEight, hZL6]
      have yRange : 17 ≤ Y 6 ∧ Y 6 ≤ 18 := by
        rw [zAfter, hZB6, hEight, hZL6] at zy
        omega
      have yAfter : carry Y 7 = 1 := by
        change (Y 6 + carry Y 6) / 10 = 1
        rw [hYL6, Nat.add_zero]
        omega
      rw [yAfter, hYB6, hYL6] at ya
      exact Or.inr (by omega)
    · have zBack7 : backCarry Z (K + 1) 7 = 0 := by omega
      have zAfter : carry Z 7 = 1 := by
        change (Z 6 + carry Z 6) / 10 = 1
        rw [hNine, hZL6]
      rw [zAfter, hZB6, hNine, hZL6, zBack7] at zy
      have yNine : Y 6 = 9 := by omega
      have yBack7 : backCarry Y (K + 1) 7 = 1 := by
        rw [hYB6, yNine] at yBack
        omega
      have yAfter : carry Y 7 = 0 := by
        change (Y 6 + carry Y 6) / 10 = 0
        rw [yNine, hYL6]
      rw [yAfter, hYB6, yNine, hYL6, yBack7] at ya
      exact Or.inl (by omega)
  have bInner := backCarry_bounded B U 7 hC.outgoing.source_admissible.2.2.1
  have bBack := backward B U 6 hC.outgoing.source_admissible (by omega)
  change backCarry B U 6 = (B 6 + backCarry B U 7) / 10 at bBack
  rw [hBB6] at bBack
  have bSmall : B 6 ≤ 9 := by omega
  have bAfter : carry B 7 = 0 := by
    change (B 6 + carry B 6) / 10 = 0
    rw [hBL6, Nat.add_zero]
    omega
  have bg := nongrowing B G U 6 hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  change G 6 + 10 * (carry B 7 + backCarry B U 6) =
    2 * B 6 + carry B 6 + backCarry B U 7 at bg
  rw [bAfter, hBB6, hBL6] at bg
  have gBack := backward G U 6 hC.outgoing.middle_admissible (by omega)
  change backCarry G U 6 = (G 6 + backCarry G U 7) / 10 at gBack
  rw [hGB6] at gBack
  have bFour : B 6 ≤ 4 := by omega
  have aBound := hR.a_admissible.2.2.1 6 (by omega)
  have aInner := backCarry_bounded A (K + 1) 7 hR.a_admissible.2.2.1
  have aBack := backward A (K + 1) 6 hR.a_admissible (by omega)
  change backCarry A (K + 1) 6 =
    (A 6 + backCarry A (K + 1) 7) / 10 at aBack
  have ab := growing A B (K + 1) 6 hC.incoming_admissible
    hC.incoming_growing hAB (by decide) (by omega)
  change B 6 + 10 * (carry A 7 + backCarry A (K + 1) 5) =
    A 6 + A 5 + carry A 6 + backCarry A (K + 1) 6 at ab
  rw [hAB5, hA5, hAL6] at ab
  rcases aCases with hNine | hLarge
  · have aAfter : carry A 7 = 0 := by
      change (A 6 + carry A 6) / 10 = 0
      rw [hNine, hAL6]
    omega
  · have aAfter : carry A 7 = 1 := by
      change (A 6 + carry A 6) / 10 = 1
      rw [hAL6, Nat.add_zero]
      omega
    have aBack6 : backCarry A (K + 1) 6 = 1 := by omega
    omega

private theorem lower_four_upper_start
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hA4 : A 4 = 2 ∨ A 4 = 11)
    (hAL5 : carry A 5 = A 4 / 10) (hBB5 : backCarry B U 5 = 0) :
    A 4 = 11 ∧ Y 4 = 15 ∧ Z 4 = 7 ∧
    carry Y 5 = 1 ∧ backCarry Y (K + 1) 5 = 0 ∧
    carry Z 5 = 0 ∧ backCarry Z (K + 1) 5 = 1 ∧
    carry A 5 = 1 ∧ backCarry A (K + 1) 4 = 1 ∧
    ((Q 4 = 1 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 0) ∨
      (Q 4 = 10 ∧ carry Q 5 = 1 ∧ backCarry Q K 4 = 1)) := by
  have width := hC.width
  have hAB : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have qBound := hR.w_admissible.2.2.1 4 (by omega)
  have qBackBound := backCarry_bounded Q K 4 hR.w_admissible.2.2.1
  have qInner := backCarry_bounded Q K 5 hR.w_admissible.2.2.1
  have qLow5 : carry Q 5 = (Q 4 + 1) / 10 := by
    change (Q 4 + carry Q 4) / 10 = (Q 4 + 1) / 10
    rw [hQL4]
  have qBack := backward Q K 4 hR.w_admissible (by omega)
  change backCarry Q K 4 = (Q 4 + backCarry Q K 5) / 10 at qBack
  have qz := growing Q Z K 4 hR.w_admissible hR.w_growth
    hR.wz_columns (by decide) (by omega)
  change Z 4 + 10 * (carry Q 5 + backCarry Q K 3) =
    Q 4 + Q 3 + carry Q 4 + backCarry Q K 4 at qz
  rw [hQB3, hQ3, hQL4] at qz
  have zInner := backCarry_bounded Z (K + 1) 5 hR.z_admissible.2.2.1
  have zBack := backward Z (K + 1) 4 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 4 =
    (Z 4 + backCarry Z (K + 1) 5) / 10 at zBack
  rw [hZB4] at zBack
  have zSmall : Z 4 ≤ 9 := by omega
  have zAfter : carry Z 5 = 0 := by
    change (Z 4 + carry Z 4) / 10 = 0
    rw [hZL4, Nat.add_zero]
    omega
  have zy := nongrowing Z Y (K + 1) 4 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 4 + 10 * (carry Z 5 + backCarry Z (K + 1) 4) =
    2 * Z 4 + carry Z 4 + backCarry Z (K + 1) 5 at zy
  rw [zAfter, hZB4, hZL4] at zy
  have yBound := hR.y_admissible.2.2.1 4 (by omega)
  have yInner := backCarry_bounded Y (K + 1) 5 hR.y_admissible.2.2.1
  have yBack := backward Y (K + 1) 4 hR.y_admissible (by omega)
  change backCarry Y (K + 1) 4 =
    (Y 4 + backCarry Y (K + 1) 5) / 10 at yBack
  rw [hYB4] at yBack
  have yLower : 9 ≤ Y 4 := by omega
  have yAfter : carry Y 5 = 1 := by
    change (Y 4 + carry Y 4) / 10 = 1
    rw [hYL4]
    omega
  have ya := nongrowing Y A (K + 1) 4 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 4 + 10 * (carry Y 5 + backCarry Y (K + 1) 4) =
    2 * Y 4 + carry Y 4 + backCarry Y (K + 1) 5 at ya
  rw [yAfter, hYB4, hYL4] at ya
  have aInner := backCarry_bounded A (K + 1) 5 hR.a_admissible.2.2.1
  have aBack := backward A (K + 1) 4 hR.a_admissible (by omega)
  change backCarry A (K + 1) 4 =
    (A 4 + backCarry A (K + 1) 5) / 10 at aBack
  have aEleven : A 4 = 11 := by
    rcases hA4 with hTwo | hEleven
    · have yTen : Y 4 = 10 := by omega
      have yBack5 : backCarry Y (K + 1) 5 = 1 := by omega
      have zFive : Z 4 = 5 := by omega
      have zBack5 : backCarry Z (K + 1) 5 = 0 := by omega
      have qAfter : carry Q 5 = 1 := by omega
      have qNine : Q 4 = 9 := by omega
      have qBack4 : backCarry Q K 4 = 0 := by omega
      have qBack5 : backCarry Q K 5 = 0 := by omega
      have qInner6 := backCarry_bounded Q K 6 hR.w_admissible.2.2.1
      have qBackAt5 := backward Q K 5 hR.w_admissible (by omega)
      change backCarry Q K 5 = (Q 5 + backCarry Q K 6) / 10 at qBackAt5
      rw [qBack5] at qBackAt5
      have qSmall5 : Q 5 ≤ 9 := by omega
      have zBackAt5 := backward Z (K + 1) 5 hR.z_admissible (by omega)
      change backCarry Z (K + 1) 5 =
        (Z 5 + backCarry Z (K + 1) 6) / 10 at zBackAt5
      rw [zBack5] at zBackAt5
      have zSmall5 : Z 5 ≤ 9 := by omega
      have qLow6 : carry Q 6 = (Q 5 + 1) / 10 := by
        change (Q 5 + carry Q 5) / 10 = (Q 5 + 1) / 10
        rw [qAfter]
      have qz5 := growing Q Z K 5 hR.w_admissible hR.w_growth
        hR.wz_columns (by decide) (by omega)
      change Z 5 + 10 * (carry Q 6 + backCarry Q K 4) =
        Q 5 + Q 4 + carry Q 5 + backCarry Q K 5 at qz5
      rw [qBack4, qNine, qAfter, qBack5] at qz5
      have qFiveNine : Q 5 = 9 := by
        by_cases hNine : Q 5 = 9
        · exact hNine
        · have qEight : Q 5 ≤ 8 := by omega
          have qAfter6 : carry Q 6 = 0 := by omega
          omega
      have qAfter6 : carry Q 6 = 1 := by omega
      have zFiveNine : Z 5 = 9 := by omega
      have zBack6 : backCarry Z (K + 1) 6 = 0 := by omega
      have zAfter6 : carry Z 6 = 0 := by
        change (Z 5 + carry Z 5) / 10 = 0
        rw [zFiveNine, zAfter]
      have zy5 := nongrowing Z Y (K + 1) 5 hR.z_admissible
        hR.z_nongrowth hR.zy_columns (by omega)
      change Y 5 + 10 * (carry Z 6 + backCarry Z (K + 1) 5) =
        2 * Z 5 + carry Z 5 + backCarry Z (K + 1) 6 at zy5
      rw [zAfter6, zBack5, zFiveNine, zAfter, zBack6] at zy5
      have yEighteen : Y 5 = 18 := by omega
      have yAfter6 : carry Y 6 = 1 := by
        change (Y 5 + carry Y 5) / 10 = 1
        rw [yEighteen, yAfter]
      have ya5 := nongrowing Y A (K + 1) 5 hR.y_admissible
        hR.y_nongrowth hR.ya_columns (by omega)
      change A 5 + 10 * (carry Y 6 + backCarry Y (K + 1) 5) =
        2 * Y 5 + carry Y 5 + backCarry Y (K + 1) 6 at ya5
      rw [yAfter6, yBack5, yEighteen, yAfter] at ya5
      have aLarge : 17 ≤ A 5 := by omega
      have aBound5 := hR.a_admissible.2.2.1 5 (by omega)
      have aLow5 : carry A 5 = 0 := by simpa only [hTwo] using hAL5
      have aAfter6 : carry A 6 = 1 := by
        change (A 5 + carry A 5) / 10 = 1
        rw [aLow5, Nat.add_zero]
        omega
      have aInner6 := backCarry_bounded A (K + 1) 6 hR.a_admissible.2.2.1
      have aBackAt5 := backward A (K + 1) 5 hR.a_admissible (by omega)
      change backCarry A (K + 1) 5 =
        (A 5 + backCarry A (K + 1) 6) / 10 at aBackAt5
      have aBack5 : backCarry A (K + 1) 5 = 1 := by omega
      have aBack4 : backCarry A (K + 1) 4 = 0 := by omega
      have ab5 := growing A B (K + 1) 5 hC.incoming_admissible
        hC.incoming_growing hAB (by decide) (by omega)
      change B 5 + 10 * (carry A 6 + backCarry A (K + 1) 4) =
        A 5 + A 4 + carry A 5 + backCarry A (K + 1) 5 at ab5
      rw [aAfter6, aBack4, hTwo, aLow5, aBack5] at ab5
      have bBackAt5 := backward B U 5 hC.outgoing.source_admissible (by omega)
      change backCarry B U 5 = (B 5 + backCarry B U 6) / 10 at bBackAt5
      rw [hBB5] at bBackAt5
      omega
    · exact hEleven
  have yFifteen : Y 4 = 15 := by omega
  have yBack5 : backCarry Y (K + 1) 5 = 0 := by omega
  have zSeven : Z 4 = 7 := by omega
  have zBack5 : backCarry Z (K + 1) 5 = 1 := by omega
  have aLow5 : carry A 5 = 1 := by simpa only [aEleven] using hAL5
  have aBack4 : backCarry A (K + 1) 4 = 1 := by omega
  have qCases :
      (Q 4 = 1 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 0) ∨
      (Q 4 = 10 ∧ carry Q 5 = 1 ∧ backCarry Q K 4 = 1) := by
    by_cases hZero : carry Q 5 = 0
    · have qSmall : Q 4 ≤ 1 := by omega
      have hBack : backCarry Q K 4 = 0 := by omega
      exact Or.inl ⟨by omega, hZero, hBack⟩
    · have hOne : carry Q 5 = 1 := by omega
      have qLarge : 10 ≤ Q 4 := by omega
      have hBack : backCarry Q K 4 = 1 := by omega
      exact Or.inr ⟨by omega, hOne, hBack⟩
  exact ⟨aEleven, yFifteen, zSeven, yAfter, yBack5, zAfter, zBack5,
    aLow5, aBack4, qCases⟩

private theorem lower_four_continue_blocked
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hA4 : A 4 = 11)
    (hYL5 : carry Y 5 = 1) (hYB5 : backCarry Y (K + 1) 5 = 0)
    (hZL5 : carry Z 5 = 0) (hZB5 : backCarry Z (K + 1) 5 = 1)
    (hAL5 : carry A 5 = 1) (hAB4 : backCarry A (K + 1) 4 = 1)
    (hQ4 : (Q 4 = 1 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 0) ∨
      (Q 4 = 10 ∧ carry Q 5 = 1 ∧ backCarry Q K 4 = 1))
    (hBL5 : carry B 5 = 1) (hBB5 : backCarry B U 5 = 0)
    (hGB5 : backCarry G U 5 = 0) (hG5 : G 5 = 9) : False := by
  have width := hC.width
  have hAB : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have qPrevious : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with h | h <;> rcases h with ⟨hq, hc, hb⟩ <;> omega
  have qBound := hR.w_admissible.2.2.1 5 (by omega)
  have qCurrent := carry_bounded Q K hR.w_admissible.2.2.1 5 (by omega)
  have qBackBound := backCarry_bounded Q K 5 hR.w_admissible.2.2.1
  have qInner := backCarry_bounded Q K 6 hR.w_admissible.2.2.1
  have qLow6 : carry Q 6 = (Q 5 + carry Q 5) / 10 := rfl
  have qBack := backward Q K 5 hR.w_admissible (by omega)
  change backCarry Q K 5 = (Q 5 + backCarry Q K 6) / 10 at qBack
  have qz := growing Q Z K 5 hR.w_admissible hR.w_growth
    hR.wz_columns (by decide) (by omega)
  change Z 5 + 10 * (carry Q 6 + backCarry Q K 4) =
    Q 5 + Q 4 + carry Q 5 + backCarry Q K 5 at qz
  have qzReduced : Z 5 + 10 * carry Q 6 = Q 5 + 1 + backCarry Q K 5 := by
    omega
  have zUpper : Z 5 ≤ 11 := by
    by_cases hZero : carry Q 6 = 0
    · have qSmall : Q 5 ≤ 9 := by omega
      omega
    · have hOne : carry Q 6 = 1 := by omega
      omega
  have zInner := backCarry_bounded Z (K + 1) 6 hR.z_admissible.2.2.1
  have zBack := backward Z (K + 1) 5 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 5 =
    (Z 5 + backCarry Z (K + 1) 6) / 10 at zBack
  rw [hZB5] at zBack
  have zLower : 9 ≤ Z 5 := by omega
  have zLow6 : carry Z 6 = Z 5 / 10 := by
    change (Z 5 + carry Z 5) / 10 = Z 5 / 10
    rw [hZL5, Nat.add_zero]
  have zy := nongrowing Z Y (K + 1) 5 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 5 + 10 * (carry Z 6 + backCarry Z (K + 1) 5) =
    2 * Z 5 + carry Z 5 + backCarry Z (K + 1) 6 at zy
  rw [hZB5, hZL5] at zy
  have yCases : Y 5 ≤ 3 ∨ Y 5 = 9 := by
    by_cases hNine : Z 5 = 9
    · have zBack6 : backCarry Z (K + 1) 6 = 1 := by omega
      have zAfter : carry Z 6 = 0 := by omega
      exact Or.inr (by omega)
    · have zTen : 10 ≤ Z 5 := by omega
      have zAfter : carry Z 6 = 1 := by omega
      exact Or.inl (by omega)
  have yInner := backCarry_bounded Y (K + 1) 6 hR.y_admissible.2.2.1
  have yBack := backward Y (K + 1) 5 hR.y_admissible (by omega)
  change backCarry Y (K + 1) 5 =
    (Y 5 + backCarry Y (K + 1) 6) / 10 at yBack
  rw [hYB5] at yBack
  have yLow6 : carry Y 6 = (Y 5 + 1) / 10 := by
    change (Y 5 + carry Y 5) / 10 = (Y 5 + 1) / 10
    rw [hYL5]
  have ya := nongrowing Y A (K + 1) 5 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 5 + 10 * (carry Y 6 + backCarry Y (K + 1) 5) =
    2 * Y 5 + carry Y 5 + backCarry Y (K + 1) 6 at ya
  rw [hYB5, hYL5] at ya
  have aSmall : A 5 ≤ 9 := by
    rcases yCases with hSmall | hNine
    · have yAfter : carry Y 6 = 0 := by omega
      omega
    · have yAfter : carry Y 6 = 1 := by omega
      have yBack6 : backCarry Y (K + 1) 6 = 0 := by omega
      omega
  have aInner := backCarry_bounded A (K + 1) 6 hR.a_admissible.2.2.1
  have aBack := backward A (K + 1) 5 hR.a_admissible (by omega)
  change backCarry A (K + 1) 5 =
    (A 5 + backCarry A (K + 1) 6) / 10 at aBack
  have aLow6 : carry A 6 = (A 5 + 1) / 10 := by
    change (A 5 + carry A 5) / 10 = (A 5 + 1) / 10
    rw [hAL5]
  have ab := growing A B (K + 1) 5 hC.incoming_admissible
    hC.incoming_growing hAB (by decide) (by omega)
  change B 5 + 10 * (carry A 6 + backCarry A (K + 1) 4) =
    A 5 + A 4 + carry A 5 + backCarry A (K + 1) 5 at ab
  rw [hAB4, hA4, hAL5] at ab
  have bInner := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have bBack := backward B U 5 hC.outgoing.source_admissible (by omega)
  change backCarry B U 5 = (B 5 + backCarry B U 6) / 10 at bBack
  rw [hBB5] at bBack
  have bSmall : B 5 ≤ 9 := by omega
  have bLow6 : carry B 6 = (B 5 + 1) / 10 := by
    change (B 5 + carry B 5) / 10 = (B 5 + 1) / 10
    rw [hBL5]
  have bg := nongrowing B G U 5 hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  change G 5 + 10 * (carry B 6 + backCarry B U 5) =
    2 * B 5 + carry B 5 + backCarry B U 6 at bg
  rw [hG5, hBB5, hBL5] at bg
  have bCases : (B 5 = 4 ∧ carry B 6 = 0 ∧ backCarry B U 6 = 0) ∨
      (B 5 = 9 ∧ carry B 6 = 1 ∧ backCarry B U 6 = 0) := by
    by_cases hZero : carry B 6 = 0
    · exact Or.inl ⟨by omega, hZero, by omega⟩
    · have hOne : carry B 6 = 1 := by omega
      exact Or.inr ⟨by omega, hOne, by omega⟩
  have gInner := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have gBack := backward G U 5 hC.outgoing.middle_admissible (by omega)
  change backCarry G U 5 = (G 5 + backCarry G U 6) / 10 at gBack
  rw [hGB5, hG5] at gBack
  have gBack6 : backCarry G U 6 = 0 := by omega
  rcases bCases with hFour | hNine
  · rcases hFour with ⟨bFour, bAfter, bBack6⟩
    have aTwo : A 5 = 2 := by
      by_cases hNine : A 5 = 9
      · have aAfter : carry A 6 = 1 := by omega
        have aBackBit := backCarry_bounded A (K + 1) 5 hR.a_admissible.2.2.1
        omega
      · have aEight : A 5 ≤ 8 := by omega
        have aAfter : carry A 6 = 0 := by omega
        have aBack5 : backCarry A (K + 1) 5 = 0 := by omega
        omega
    have yZero : Y 5 = 0 := by
      rcases yCases with hSmall | hNine
      · have yAfter : carry Y 6 = 0 := by omega
        omega
      · have yAfter : carry Y 6 = 1 := by omega
        have yBack6 : backCarry Y (K + 1) 6 = 0 := by omega
        omega
    have yAfter : carry Y 6 = 0 := by omega
    have yBack6 : backCarry Y (K + 1) 6 = 1 := by omega
    have zAfter : carry Z 6 = 1 := by
      by_cases hZero : carry Z 6 = 0
      · omega
      · omega
    have zTen : Z 5 = 10 := by omega
    have zBack6 : backCarry Z (K + 1) 6 = 0 := by omega
    have aAfter : carry A 6 = 0 := by omega
    have aBack5 : backCarry A (K + 1) 5 = 0 := by omega
    have qCases :
        (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0) ∨
        (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1) := by
      by_cases hZero : carry Q 6 = 0
      · have qSmall : Q 5 ≤ 9 := by omega
        have qBack5 : backCarry Q K 5 = 0 := by
          by_cases hBack : backCarry Q K 5 = 0
          · exact hBack
          · have hOne : backCarry Q K 5 = 1 := by omega
            have qEight : Q 5 = 8 := by omega
            omega
        exact Or.inl ⟨by omega, hZero, qBack5⟩
      · have hOne : carry Q 6 = 1 := by omega
        exact Or.inr ⟨by omega, hOne, by omega⟩
    exact lower_four_two_blocked P Q Z Y A B G E K U hR hC hK qCases
      zBack6 zAfter yAfter yBack6 aTwo aAfter aBack5 bAfter bBack6 gBack6
  · rcases hNine with ⟨bNine, bAfter, bBack6⟩
    have aSeven : A 5 = 7 := by
      by_cases hNine : A 5 = 9
      · have aAfter : carry A 6 = 1 := by omega
        have aBackBit := backCarry_bounded A (K + 1) 5 hR.a_admissible.2.2.1
        omega
      · have aEight : A 5 ≤ 8 := by omega
        have aAfter : carry A 6 = 0 := by omega
        have aBack5 : backCarry A (K + 1) 5 = 0 := by omega
        omega
    have yThree : Y 5 = 3 := by
      rcases yCases with hSmall | hNine
      · have yAfter : carry Y 6 = 0 := by omega
        omega
      · have yAfter : carry Y 6 = 1 := by omega
        have yBack6 : backCarry Y (K + 1) 6 = 0 := by omega
        omega
    have yAfter : carry Y 6 = 0 := by omega
    have yBack6 : backCarry Y (K + 1) 6 = 0 := by omega
    have zAfter : carry Z 6 = 1 := by
      by_cases hZero : carry Z 6 = 0
      · omega
      · omega
    have zEleven : Z 5 = 11 := by omega
    have zBack6 : backCarry Z (K + 1) 6 = 1 := by omega
    have qAfter : carry Q 6 = 0 := by
      by_cases hZero : carry Q 6 = 0
      · exact hZero
      · have hOne : carry Q 6 = 1 := by omega
        omega
    have qNine : Q 5 = 9 := by omega
    have qBack5 : backCarry Q K 5 = 1 := by omega
    have aAfter : carry A 6 = 0 := by omega
    have aBack5 : backCarry A (K + 1) 5 = 0 := by omega
    exact lower_nine_seven_blocked P Q Z Y A B G E K U hR hC hK
      qNine qAfter qBack5 zBack6 zAfter yAfter yBack6
      aSeven aAfter aBack5 bAfter bBack6 gBack6

/-- In the actual E4=4 orientation, neither of the two G5=9
continuations survives its true column6 equations. The first high E
exit is therefore at5; k=5 remains allowed. -/
theorem lower_four_exit_at_five
    (P Q Z Y A B G E : Nat → Nat) (K U k : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hNext : SevenFiveFollowing A B G E (K + 1) U 3 k) (hE4 : E 4 = 4) :
    A 4 = 11 ∧ Y 4 = 15 ∧ Z 4 = 7 ∧
    ((Q 4 = 1 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 0) ∨
      (Q 4 = 10 ∧ carry Q 5 = 1 ∧ backCarry Q K 4 = 1)) ∧
    LowerMiddleNineCut G E U 5 ∧ G 5 ≤ 8 ∧ E 5 = G 5 + 10 ∧
    10 ≤ E 5 ∧ E 5 ≤ 18 ∧ 5 ≤ k ∧ 2 * 5 < U + 1 ∧
    row3 E (U + 1) 5 ≤ 9 := by
  rcases hNext with ⟨hIn, _hPorts, _hG3, _hB4, _hPhase, hCases⟩
  rcases hCases with hEight | hNine
  · rcases hEight.2.2 with h13 | h14
    · have hThirteen := h13.2.2.1
      change E 4 = 13 at hThirteen
      omega
    · have hFourteen := h14.2.2.1
      change E 4 = 14 at hFourteen
      omega
  · rcases hNine with ⟨_hB4, hA4, hBB5, _hG4, hBL5, _hGL5, hOrient⟩
    rcases hOrient with hLower | hMiddle
    · rcases hLower with ⟨_hGB4, hGB5, _hE4, _hEB5, _hPhase5, hCut5,
        s, hs, hsk, hHalf, _hAt, hSmall, hOutput, hFinal, hBand⟩
      have aLow : carry A 5 = A 4 / 10 := by
        simpa only [Nat.reduceAdd] using hIn.low_quotient
      have aCases : A 4 = 2 ∨ A 4 = 11 := by
        simpa only [Nat.reduceAdd] using hA4
      have bBack5 : backCarry B U 5 = 0 := by
        simpa only [Nat.reduceAdd] using hBB5
      have bLow5 : carry B 5 = 1 := by
        simpa only [Nat.reduceAdd] using hBL5
      have gBack5 : backCarry G U 5 = 0 := by
        simpa only [Nat.reduceAdd] using hGB5
      obtain ⟨aEleven, yFifteen, zSeven, yLow5, yBack5, zLow5, zBack5,
        aLow5, aBack4, qCases⟩ :=
        lower_four_upper_start P Q Z Y A B G E K U hR hC hK
          hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 aCases aLow bBack5
      have sFive : s = 5 := by
        by_cases hEq : s = 5
        · exact hEq
        · have hG5 : G 5 = 9 := (hBand 5 (by omega) (by omega)).1
          exact False.elim (lower_four_continue_blocked P Q Z Y A B G E K U
            hR hC hK aEleven yLow5 yBack5 zLow5 zBack5 aLow5 aBack4
            qCases bLow5 bBack5 gBack5 hG5)
      subst s
      refine ⟨aEleven, yFifteen, zSeven, qCases, ?_, hSmall, hOutput,
        by omega, by omega, hsk, hHalf, hFinal⟩
      simpa only [Nat.reduceAdd] using hCut5
    · have hFive := hMiddle.2.2.1
      change E 4 = 5 at hFive
      omega

#print axioms FiveOutputPhase
#print axioms five_output_phase
#print axioms five_phase_reflected_restrictions
#print axioms middle_nine_before_same_high
#print axioms LowerMiddleNineCut
#print axioms lower_middle_before_same_high
#print axioms SevenFiveFollowing
#print axioms seven_five_following
#print axioms lower_four_exit_at_five

end Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
