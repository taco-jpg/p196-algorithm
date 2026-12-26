import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
This attaches to the selected SAME5279 row at t-18 of the existing
Source35 history. Firstness through t makes its following row at t-17
nonpalindromic. It does not transfer the final palindrome at t+1 to t-17.
The complete prior physical history and finite nine corridor are retained.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem first_high_or_all_low (u : Nat → Nat) :
    ∀ B : Nat,
      (∃ j : Nat, j < B ∧ 10 ≤ u j ∧ ∀ r, r < j → u r ≤ 9) ∨
      (∀ r, r < B → u r ≤ 9) := by
  intro B
  induction B with
  | zero =>
    right
    intro r hr
    omega
  | succ B ih =>
    rcases ih with hFound | hAll
    · obtain ⟨j, hj, hHigh, hEarlier⟩ := hFound
      left
      exact ⟨j, by omega, hHigh, hEarlier⟩
    · by_cases hHigh : 10 ≤ u B
      · left
        exact ⟨B, by omega, hHigh, hAll⟩
      · right
        intro r hr
        by_cases hEarlier : r < B
        · exact hAll r hEarlier
        · have hEq : r = B := by omega
          have hLow : u B ≤ 9 := by omega
          simpa only [hEq] using hLow

theorem actual196_source35_five_two_seven_nine_first_high
    (t : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 (t-18)) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = 9)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    ∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 ((t-18)-1)) p W ∧
      Admissible W (columnSum p W) ∧
      12 ≤ W ∧ 18 ≤ (t-18) ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p W) 0, carry (columnSum p W) 1,
        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p W) W, carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p W 4 = 9+e ∧
      carry (columnSum p W) 5 = e ∧
      carry (columnSum p W) (W-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨
       (e = 1 ∧ columnSum d W 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ W ∧ 9 ≤ ((t-18)-1) ∧
      Canonical (orbit 196 ((t-18)-2)) q W ∧
      Canonical (orbit 196 ((t-18)-3)) v V ∧
      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧
      V+1 = W ∧
      nextWidth (columnSum q W) W = W ∧
      nextWidth (columnSum v V) V = W ∧
      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧
      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧
      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,
        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ W ∧ 11 ≤ ((t-18)-1) ∧
      columnSum q W 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q W) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧
        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧
      12 ≤ W ∧ 17 ≤ ((t-18)-1) ∧
      carry (columnSum q W) (W-5) = 0 ∧
      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) V W j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) V W i ∧
        i+4 < V ∧ 2*i < V ∧
        36 ≤ t ∧ carry (columnSum d W) W = 0 ∧
        ¬ Palindrome (orbit 196 (t-17)) ∧
        ∃ j : Nat, i ≤ j ∧ j < W ∧ 10 ≤ columnSum d W j ∧
          (∀ r, r < j → columnSum d W r ≤ 9) ∧
          (j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18) ∧
          (i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨
            columnSum v V i = 16) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure
      (t-18) d W hd hW h0 h1 h2 h3
  have ht36 : 36 ≤ t := by omega
  have hNextTime : (t-18)+1 = t-17 := by omega
  have hNextNonpal : ¬ Palindrome (orbit 196 (t-17)) :=
    hfirst (t-17) (Nat.sub_le t 17)
  have hdAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-18)) d W hd
  have hdNG : carry (columnSum d W) W = 0 :=
    NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)
  have hStep : step (value d W) = orbit 196 (t-17) := by
    calc
      step (value d W) = step (orbit 196 (t-18)) := congrArg step hd.2.2.2
      _ = orbit 196 ((t-18)+1) := rfl
      _ = orbit 196 (t-17) := congrArg (orbit 196) hNextTime
  have hHighExists :
      ∃ j : Nat, j < W ∧ 10 ≤ columnSum d W j ∧
        ∀ r, r < j → columnSum d W r ≤ 9 := by
    rcases first_high_or_all_low (columnSum d W) W with hFound | hAll
    · exact hFound
    · have hPal : Palindrome (step (value d W)) :=
        (DecimalDigits.step_palindrome_iff_no_overflow d W
          hd.1 hd.2.1 hd.2.2.1 hdNG).mpr hAll
      rw [hStep] at hPal
      exact (hNextNonpal hPal).elim
  obtain ⟨j, hjW, hjHigh, hBeforeHigh⟩ := hHighExists
  have hBeforeI : ∀ r, r < i → columnSum d W r ≤ 9 := by
    intro r hri
    by_cases hr5 : 5 ≤ r
    · have hNine : columnSum d W r = 9 :=
        (hEarlier r hr5 hri).2.2.2.1
      omega
    · have hCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl <;> omega
  have hij : i ≤ j := by
    by_cases hBound : i ≤ j
    · exact hBound
    · have hLow := hBeforeI j (by omega)
      omega
  have hHighAtDeparture :
      (10 ≤ columnSum d W i ↔
        columnSum v V i = 17 ∨ columnSum v V i = 18) := by
    have hCuts := hProfile
    dsimp only [FirstDepartureProfile] at hCuts
    rcases hCuts with ⟨_, _, hAlpha, hBeta, _, _, _, _, _, _, hCases⟩
    rcases hCases with h14 | h15 | h16 | h17 | h18
    · rcases h14 with ⟨hv14, _, hTail⟩
      rcases hTail with hZero | hOne
      · rcases hZero with ⟨_, _, _, _, hdEq⟩
        constructor <;> intro h <;> omega
      · rcases hOne with ⟨_, _, _, hdEq⟩
        constructor <;> intro h <;> omega
    · rcases h15 with ⟨hv15, _, _, _, hdEq⟩
      constructor <;> intro h <;> omega
    · rcases h16 with ⟨hv16, _, _, _, hdEq⟩
      constructor <;> intro h <;> omega
    · rcases h17 with ⟨hv17, _, _, _, hdEq⟩
      constructor <;> intro h <;> omega
    · rcases h18 with ⟨hv18, _, _, _, hdEq⟩
      constructor <;> intro h <;> omega
  have hSamePosition :
      (j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18) := by
    constructor
    · intro hEq
      apply hHighAtDeparture.mp
      simpa only [hEq] using hjHigh
    · intro hValue
      have hHigh := hHighAtDeparture.mpr hValue
      by_cases hEq : j = i
      · exact hEq
      · have hLow := hBeforeHigh i (by omega)
        omega
  have hLaterPosition :
      (i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨
        columnSum v V i = 16) := by
    constructor
    · intro hAfter
      have hNotHigh : ¬ (columnSum v V i = 17 ∨ columnSum v V i = 18) := by
        intro hValue
        have hEq := hSamePosition.mpr hValue
        omega
      have hLower : 14 ≤ columnSum v V i := hProfile.1
      have hUpper : columnSum v V i ≤ 18 := hProfile.2.1
      omega
    · intro hValue
      by_cases hEq : j = i
      · have hHigh := hSamePosition.mp hEq
        omega
      · omega
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle,
    ht36, hdNG, hNextNonpal,
    j, hij, hjW, hjHigh, hBeforeHigh, hSamePosition, hLaterPosition⟩

#print axioms actual196_source35_five_two_seven_nine_first_high

end P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh
