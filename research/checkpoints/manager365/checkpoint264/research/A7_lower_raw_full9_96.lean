import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.FiveOutputPhase; all 3 explicit outer arguments.
example (q : Nat → Nat) (L i : Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.FiveOutputPhase q L i ↔
    (carry q i = 0 ∧ carry (row1 q L) i = 1 ∧
    carry (row2 q L) i = 0) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_output_phase; all 8 explicit outer arguments.
example
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hLow : carry q i = 0) (hSecond : carry (row2 q L) i = 0)
    (hFive : q i = 5) :
    FiveOutputPhase q L (i + 1) ∧
      row1 q L i = 10 + backCarry q L (i + 1) ∧
      row2 q L i = 2 * backCarry q L (i + 1) +
        carry (row1 q L) i + backCarry (row1 q L) L (i + 1) ∧
      row2 q L i ≤ 4 := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_output_phase q L i hC hi hLow hSecond hFive

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_phase_reflected_restrictions; all 6 explicit outer arguments.
example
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
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_phase_reflected_restrictions q L i hC hi hPhase

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.middle_nine_before_same_high; all 12 explicit outer arguments.
example
    (B G E : Nat → Nat) (U a k : Nat)
    (hC : SameEdges B G E U) (ha : 0 < a) (hak : a ≤ k)
    (hk : k < U) (hs : MiddleNineCut G U a) (hHigh : 10 ≤ E k) :
    ∃ s, a ≤ s ∧ s < k ∧ MiddleNineCut G U s ∧
      MiddleNineExit B G E U s ∧
      (∀ n, a ≤ n → n < s →
        G n = 9 ∧ E n = 0 ∧ MiddleNineCut G U n ∧
        SourcePhaseCell (carry B n) (backCarry B U n) (B n)
          (carry B (n + 1)) (backCarry B U (n + 1))) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.middle_nine_before_same_high B G E U a k hC ha hak hk hs hHigh

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerMiddleNineCut; all 4 explicit outer arguments.
example (G E : Nat → Nat) (U i : Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerMiddleNineCut G E U i ↔
    (G (i - 1) = 9 ∧ carry G i = 1 ∧ backCarry G U i = 0 ∧
    carry E i = 0 ∧ backCarry E (U + 1) i = 1) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_middle_before_same_high; all 14 explicit outer arguments.
example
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
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_middle_before_same_high G E U a k hG hE hg hm ha hak hk hs hHigh

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.SevenFiveFollowing; all 8 explicit outer arguments.
example (A B G E : Nat → Nat) (V U i k : Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.SevenFiveFollowing A B G E V U i k ↔
    (IncomingFollowingCell A B V i ∧ StepPorts B G E U (i + 1) ∧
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
            (carry B (n + 1)) (backCarry B U (n + 1))))))) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.seven_five_following; all 18 explicit outer arguments.
example
    (A B G E : Nat → Nat) (V U i k : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hi0 : 0 < i) (hroom : i + 1 < V)
    (hSeven : A i = 7) (hFive : E i = 5) (hPositive : 1 ≤ A (i + 1))
    (hik : i + 1 ≤ k) (hHalf : 2 * k < U + 1) (hHigh : 10 ≤ E k) :
    SevenFiveFollowing A B G E V U i k := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.seven_five_following A B G E V U i k hC hD hi0 hroom hSeven hFive hPositive hik hHalf hHigh

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_at_five; all 23 explicit outer arguments.
example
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
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_at_five P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.FiveOutputPhase
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_output_phase
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_phase_reflected_restrictions
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.middle_nine_before_same_high
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerMiddleNineCut
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_middle_before_same_high
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.SevenFiveFollowing
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.seven_five_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_at_five
