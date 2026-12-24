import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Necessary three-predecessor clock classification for the SAME actual
admissible pair history ending with outer coefficients(11,9). No incoming
clock is assumed, no new inverse witness is chosen, and no first-hit or196
exclusion is claimed. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The three alternatives retain every actual recursive terminal carry,
every original outer coefficient, and all three changing widths. -/
def ClockCases (q : Nat → Nat) (L : Nat) : Prop :=
  let T := iterPairs q L 1
  let R := iterPairs q L 2
  let Q := iterPairs q L 3
  (carry q L = 0 ∧ carry T.2 T.1 = 0 ∧ carry R.2 R.1 = 0 ∧
    q 0 = 1 ∧ T.2 0 = 2 ∧ R.2 0 = 5 ∧
    T.1 = L ∧ R.1 = L ∧ Q.1 = L) ∨
  (carry q L = 0 ∧ carry T.2 T.1 = 1 ∧ carry R.2 R.1 = 0 ∧
    q 0 = 7 ∧ T.2 0 = 14 ∧ R.2 0 = 5 ∧
    T.1 = L ∧ R.1 = L + 1 ∧ Q.1 = L + 1) ∨
  (carry q L = 1 ∧ carry T.2 T.1 = 0 ∧ carry R.2 R.1 = 0 ∧
    q 0 = 11 ∧ T.2 0 = 2 ∧ R.2 0 = 5 ∧
    T.1 = L + 1 ∧ R.1 = L + 1 ∧ Q.1 = L + 1)

/-- The small widths are eliminated by genuine symmetry and even center
coefficients, including the neutral second coefficient9. -/
theorem outer119_width_ge_four (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (h0 : q 0 = 11) (h1 : q 1 = 9) : 4 ≤ L := by
  by_cases hL : 4 ≤ L
  · exact hL
  · have hpos := ha.1
    have hs : L = 1 ∨ L = 2 ∨ L = 3 := by omega
    rcases hs with hs | hs | hs
    · have hc := ha.2.2.2.2 0 (by omega) (by omega)
      rw [h0] at hc
      omega
    · have he := ha.2.2.2.1 0 (by omega)
      have hi : L - 1 - 0 = 1 := by omega
      rw [hi, h0, h1] at he
      omega
    · have hc := ha.2.2.2.2 1 (by omega) (by omega)
      rw [h1] at hc
      omega

/-- A direct bundle of the existing physical carry/emission APIs. This
introduces no abstract free carry and no new generic head-map assertion. -/
private theorem outer_equations (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    q 0 ≤ 18 ∧ carry q (L - 1) ≤ 1 ∧ carry q L ≤ 1 ∧
    carry q L = (q 0 + carry q (L - 1)) / 10 ∧
    (carry q L = 0 →
      nextColumns q L 0 + 10 * (q 0 / 10) =
        2 * q 0 + carry q (L - 1)) ∧
    (carry q L = 1 →
      nextColumns q L 0 + 10 * (q 0 / 10) = q 0 + 1) := by
  have ht := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have hz : carry q 0 = 0 := rfl
  have hf : carry q 1 = q 0 / 10 := by
    simpa only [Nat.zero_add, hz, Nat.add_zero] using ht.1
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 (L - 1) (by omega),
    carry_bounded q L ha.2.2.1 L (Nat.le_refl L), ?_, ?_, ?_⟩
  · simpa only [Nat.sub_zero] using ht.2
  · intro hc
    have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
    simpa only [Nat.zero_add, Nat.sub_zero, hf, hc, hz, Nat.add_zero] using he
  · intro hc
    simpa only [hf] using next_column_overflow_outer q L ha.1 hc

/-- Complete necessary prior-clock split for an actual three-step history
with final outer coefficients(11,9). The result is000,010,or100 with the
listed same-row heads and widths; it asserts no realizability converse. -/
theorem three_preceding_clock_classifier (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (h0 : (iterPairs q L 3).2 0 = 11)
    (h1 : (iterPairs q L 3).2 1 = 9) :
    3 ≤ L ∧ ClockCases q L := by
  let T := iterPairs q L 1
  let R := iterPairs q L 2
  let Q := iterPairs q L 3
  have haT : Admissible T.1 T.2 := iterPairs_admissible q L 1 ha
  have haR : Admissible R.1 R.2 := iterPairs_admissible q L 2 ha
  have haQ : Admissible Q.1 Q.2 := iterPairs_admissible q L 3 ha
  have hQwidth : 4 ≤ Q.1 := outer119_width_ge_four Q.2 Q.1 haQ h0 h1
  rcases outer_equations q L ha with ⟨uBound, uHigh, uCarry, uLast, uNo, uYes⟩
  rcases outer_equations T.2 T.1 haT with
    ⟨tBound, tHigh, tCarry, tLast, tNo, tYes⟩
  rcases outer_equations R.2 R.1 haR with
    ⟨rBound, rHigh, rCarry, rLast, rNo, rYes⟩
  have hRzero : carry R.2 R.1 = 0 := by
    by_cases hz : carry R.2 R.1 = 0
    · exact hz
    · have ho : carry R.2 R.1 = 1 := by omega
      have he := rYes ho
      change Q.2 0 + 10 * (R.2 0 / 10) = R.2 0 + 1 at he
      have hQhead : Q.2 0 = 11 := h0
      rw [hQhead] at he
      omega
  have hRhead : R.2 0 = 5 := by
    have he := rNo hRzero
    change Q.2 0 + 10 * (R.2 0 / 10) =
      2 * R.2 0 + carry R.2 (R.1 - 1) at he
    have hQhead : Q.2 0 = 11 := h0
    rw [hQhead] at he
    omega
  by_cases hTzero : carry T.2 T.1 = 0
  · have hThead : T.2 0 = 2 := by
      have he := tNo hTzero
      change R.2 0 + 10 * (T.2 0 / 10) =
        2 * T.2 0 + carry T.2 (T.1 - 1) at he
      rw [hRhead] at he
      omega
    by_cases hUzero : carry q L = 0
    · have hUhead : q 0 = 1 := by
        have he := uNo hUzero
        change T.2 0 + 10 * (q 0 / 10) = 2 * q 0 + carry q (L - 1) at he
        rw [hThead] at he
        omega
      have hTw : T.1 = L := by
        change nextWidth q L = L
        simp only [nextWidth, hUzero, if_true]
      have hRw : R.1 = L := by
        change nextWidth T.2 T.1 = L
        simp only [nextWidth, hTzero, if_true]
        exact hTw
      have hQw : Q.1 = L := by
        change nextWidth R.2 R.1 = L
        simp only [nextWidth, hRzero, if_true]
        exact hRw
      refine ⟨by omega, Or.inl ?_⟩
      exact ⟨hUzero, hTzero, hRzero, hUhead, hThead, hRhead, hTw, hRw, hQw⟩
    · have hUone : carry q L = 1 := by omega
      have hUhead : q 0 = 11 := by
        have he := uYes hUone
        change T.2 0 + 10 * (q 0 / 10) = q 0 + 1 at he
        rw [hThead] at he
        omega
      have hTw : T.1 = L + 1 := by
        change nextWidth q L = L + 1
        simp only [nextWidth, hUone, Nat.one_ne_zero, if_false]
      have hRw : R.1 = L + 1 := by
        change nextWidth T.2 T.1 = L + 1
        simp only [nextWidth, hTzero, if_true]
        exact hTw
      have hQw : Q.1 = L + 1 := by
        change nextWidth R.2 R.1 = L + 1
        simp only [nextWidth, hRzero, if_true]
        exact hRw
      refine ⟨by omega, Or.inr (Or.inr ?_)⟩
      exact ⟨hUone, hTzero, hRzero, hUhead, hThead, hRhead, hTw, hRw, hQw⟩
  · have hTone : carry T.2 T.1 = 1 := by omega
    have hThead : T.2 0 = 14 := by
      have he := tYes hTone
      change R.2 0 + 10 * (T.2 0 / 10) = T.2 0 + 1 at he
      rw [hRhead] at he
      omega
    have hUzero : carry q L = 0 := by
      by_cases hz : carry q L = 0
      · exact hz
      · have ho : carry q L = 1 := by omega
        have he := uYes ho
        change T.2 0 + 10 * (q 0 / 10) = q 0 + 1 at he
        rw [hThead] at he
        omega
    have hUhead : q 0 = 7 := by
      have he := uNo hUzero
      change T.2 0 + 10 * (q 0 / 10) = 2 * q 0 + carry q (L - 1) at he
      rw [hThead] at he
      omega
    have hTw : T.1 = L := by
      change nextWidth q L = L
      simp only [nextWidth, hUzero, if_true]
    have hRw : R.1 = L + 1 := by
      change nextWidth T.2 T.1 = L + 1
      simp only [nextWidth, hTone, Nat.one_ne_zero, if_false]
      exact congrArg (fun n => n + 1) hTw
    have hQw : Q.1 = L + 1 := by
      change nextWidth R.2 R.1 = L + 1
      simp only [nextWidth, hRzero, if_true]
      exact hRw
    refine ⟨by omega, Or.inr (Or.inl ?_)⟩
    exact ⟨hUzero, hTone, hRzero, hUhead, hThead, hRhead, hTw, hRw, hQw⟩

#print axioms outer119_width_ge_four
#print axioms three_preceding_clock_classifier
end P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks
