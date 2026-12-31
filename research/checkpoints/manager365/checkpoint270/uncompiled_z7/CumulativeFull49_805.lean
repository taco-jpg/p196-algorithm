import P196.Direct196Nongrowth.KFourUnitFourActualAgeCore
import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
import P196.Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore
import P196.Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual

open Lychrel196 DecimalDigits
open Direct196Nongrowth.KFourUnitFourActualAgeCore

-- Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width; all 5 explicit outer arguments.
example
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15 := by
  exact Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width
    t K w hpal hw

#print axioms Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width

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
            (carry B (n + 1)) (backCarry B U (n + 1)))))))) := Iff.rfl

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
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_at_five P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_three_forces_next_twelve; all 15 explicit arguments.
example
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 6 < V)
    (hA4 : A 4 = 11) (hAL5 : carry A 5 = 1)
    (hBL5 : carry B 5 = 1) (hBB5 : backCarry B U 5 = 0)
    (hGL5 : carry G 5 = 1) (hGB5 : backCarry G U 5 = 0)
    (hG5 : G 5 = 3) :
    B 5 = 1 ∧ A 5 = 9 ∧ carry A 6 = 1 ∧
    backCarry A V 5 = 0 ∧ backCarry A V 6 = 0 ∧
    carry B 6 = 0 ∧ backCarry B U 6 = 0 ∧
    A 6 = 9 ∧ B 6 = 9 ∧ G 6 = 18 ∧ E 6 = 12 := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_three_forces_next_twelve A B G E V U hC hRoom hA4 hAL5 hBL5 hBB5 hGL5 hGB5 hG5

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_not_thirteen; all 23 explicit arguments.
example
    (P Q Z Y A B G E : Nat → Nat) (K U k : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hNext : SevenFiveFollowing A B G E (K + 1) U 3 k) (hE4 : E 4 = 4) :
    E 5 ≠ 13 := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_not_thirteen P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerFourNextColumns; all 9 explicit arguments and complete predicate body.
example (Q Z Y A B G E : Nat → Nat) (K U : Nat) :
  Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerFourNextColumns Q Z Y A B G E K U ↔
  (carry B 6 = 0 ∧ carry G 6 = 0 ∧
  ((A 5 = 9 ∧ Y 5 = 9 ∧ Z 5 = 9 ∧ (Q 5 = 8 ∨ Q 5 = 17) ∧
    carry Y 6 = 1 ∧ backCarry Y (K + 1) 6 = 0 ∧
    carry Z 6 = 0 ∧ backCarry Z (K + 1) 6 = 1 ∧ carry A 6 = 1 ∧
    ((E 5 = 14 ∧ G 5 = 4 ∧ B 5 = 1 ∧
      backCarry A (K + 1) 5 = 0 ∧ backCarry A (K + 1) 6 = 0 ∧
      backCarry B U 6 = 1 ∧ backCarry E (U + 1) 6 = 1 ∧
      ((A 6 = 9 ∧ B 6 = 9 ∧ G 6 = 9) ∨
        (A 6 ≤ 8 ∧ B 6 = A 6 + 10 ∧ G 6 = 2 * A 6 + backCarry B U 7)) ∧
      E 6 + 10 * carry G 7 = G 6 + 4 + backCarry G U 6) ∨
     (E 5 = 15 ∧ G 5 = 5 ∧ B 5 = 2 ∧
      backCarry A (K + 1) 5 = 1 ∧ backCarry A (K + 1) 6 = 1 ∧
      backCarry B U 6 = 0 ∧
      9 ≤ A 6 ∧ B 6 + 9 = A 6 ∧ B 6 ≤ 9 ∧
      G 6 = 2 * B 6 + backCarry B U 7 ∧
      E 6 + 10 * carry G 7 = G 6 + 5 + backCarry G U 6))) ∨
   (E 5 = 18 ∧ G 5 = 8 ∧ B 5 = 3 ∧ A 5 = 1 ∧ Y 5 = 0 ∧ Z 5 = 10 ∧
    ((Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0 ∧ backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1)) ∧
    carry A 6 = 0 ∧ backCarry A (K + 1) 5 = 0 ∧ backCarry A (K + 1) 6 = 1 ∧
    backCarry B U 6 = 1 ∧ backCarry E (U + 1) 6 = 0 ∧
    (Q 6 = 0 ∨ Q 6 = 9) ∧ Z 6 = 9 ∧ Y 6 = 9 ∧ A 6 = 18 ∧ B 6 = 10 ∧
    G 6 = 1 ∧ E 6 = 9 ∧ backCarry Z (K + 1) 7 = 0 ∧
    backCarry Y (K + 1) 7 = 0 ∧ backCarry E (U + 1) 7 = 0 ∧
    backCarry B U 7 = 1 ∧ carry E 6 = 1 ∧
    carry (row1 E (U + 1)) 6 = 1 ∧ carry (row2 E (U + 1)) 6 = 1))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_next_columns; all 23 explicit arguments.
example
    (P Q Z Y A B G E : Nat → Nat) (K U k : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hNext : SevenFiveFollowing A B G E (K + 1) U 3 k) (hE4 : E 4 = 4) :

    (E 5 = 14 ∨ E 5 = 15 ∨ E 5 = 18) ∧
      5 ≤ k ∧ LowerFourNextColumns Q Z Y A B G E K U := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_next_columns P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4

example
    (P Q Z Y A B G E : Nat → Nat) (K U k : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hNext : SevenFiveFollowing A B G E (K + 1) U 3 k) (hE4 : E 4 = 4) 
    (hE18 : E 5 = 18) :
    15 ≤ K ∧ 2 * 7 < U + 1 ∧
    carry A 7 = 1 ∧ carry B 7 = 1 ∧ 9 ≤ B 7 ∧ carry B 8 = 1 ∧
    B 7 + 10 * carry A 8 = A 7 + 9 + backCarry A (K + 1) 7 ∧
    G 7 + 20 = 2 * B 7 + 1 + backCarry B U 8 ∧
    carry G 7 = 0 ∧ backCarry G U 6 = 0 ∧
    E 7 + 10 * carry G 8 = G 7 + 1 + backCarry G U 7 ∧
    ((G 7 ≤ 8 ∧ carry G 8 = 0 ∧ backCarry G U 7 = 0 ∧ E 7 = G 7 + 1) ∨
      (10 ≤ G 7 ∧ G 7 ≤ 17 ∧ carry G 8 = 1 ∧ backCarry G U 7 = 1 ∧
        E 7 + 8 = G 7)) ∧
    carry E 7 = 1 ∧ carry (row1 E (U + 1)) 7 = 1 ∧
    carry (row2 E (U + 1)) 7 + backCarry (row1 E (U + 1)) (U + 1) 7 = 1 ∧
    1 ≤ E 7 ∧ E 7 ≤ 9 ∧ E 7 ≠ 3 ∧ E 7 ≠ 8 := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_eighteen_column_seven
    P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4 hE18

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_eighteen_upper_seven; all 24 explicit outer arguments.
example
    (P Q Z Y A B G E : Nat → Nat) (K U k : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 8 ≤ K)
    (hQ3 : Q 3 = 15) (hQL4 : carry Q 4 = 1)
    (hQB3 : backCarry Q K 3 = 1)
    (hZL4 : carry Z 4 = 0) (hZB4 : backCarry Z (K + 1) 4 = 0)
    (hYL4 : carry Y 4 = 1) (hYB4 : backCarry Y (K + 1) 4 = 1)
    (hNext : SevenFiveFollowing A B G E (K + 1) U 3 k) (hE4 : E 4 = 4) 
    (hE18 : E 5 = 18) :
    carry Z 7 = 1 ∧ carry Y 7 = 0 ∧ carry Y 8 = 0 ∧
    1 ≤ Y 7 ∧ Y 7 ≤ 9 ∧ 2 ≤ A 7 ∧ A 7 ≤ 18 ∧
    A 7 = 2 * Y 7 + backCarry Y (K + 1) 8 ∧
    (Z 7 ≤ 4 ∨
      (Z 7 = 9 ∧ Y 7 = 9 ∧ A 7 = 18 ∧
        backCarry Z (K + 1) 8 = 0 ∧ backCarry Y (K + 1) 8 = 0)) ∧
    (K = 15 →
      (Z 7 = 2 ∧ Y 7 = 5 ∧ A 7 = 10 ∧ B 7 = 10 ∧ B 8 = 2 ∧
        G 7 = 1 ∧ G 8 = 6 ∧ E 7 = 2 ∧ E 8 = 7 ∧
        Q 6 = 0 ∧ Q 7 = 2 ∧ carry Q 7 = 0 ∧ carry Q 8 = 0 ∧
        backCarry Q K 6 = 0 ∧ backCarry Q K 7 = 0) ∨
      (Z 7 = 3 ∧ Y 7 = 7 ∧ A 7 = 14 ∧ B 7 = 14 ∧ B 8 = 10 ∧
        G 7 = 10 ∧ G 8 = 2 ∧ E 7 = 2 ∧ E 8 = 3 ∧
        Q 7 = 12 ∧ carry Q 8 = 1 ∧ backCarry Q K 7 = 1 ∧
        ((Q 6 = 0 ∧ carry Q 7 = 0 ∧ backCarry Q K 6 = 0) ∨
         (Q 6 = 9 ∧ carry Q 7 = 1 ∧ backCarry Q K 6 = 1)))) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_eighteen_upper_seven
    P Q Z Y A B G E K U k hR hC hK hQ3 hQL4 hQB3 hZL4 hZB4 hYL4 hYB4 hNext hE4 hE18

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.FiveOutputPhase
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_output_phase
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.five_phase_reflected_restrictions
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.middle_nine_before_same_high
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerMiddleNineCut
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_middle_before_same_high
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.SevenFiveFollowing
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.seven_five_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_at_five
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_three_forces_next_twelve
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_exit_not_thirteen
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.LowerFourNextColumns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_next_columns

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_eighteen_column_seven

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore.lower_four_eighteen_upper_seven

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourNineThirdDepartureActual
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorCore
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorActual
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following; all 16 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hC : CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U)
    (hOld : OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) :
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following t L W U V R M e g b x z y hp hC hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following; all 29 explicit outer arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate; all 13 explicit outer arguments and the full predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate; all 29 explicit outer arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded; all 13 explicit arguments and the full predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            (columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded; all 15 explicit arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded; all 29 explicit arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded; all 13 explicit arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns; all 13 explicit arguments and complete predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
  Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y ↔
  (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns; all 15 explicit arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) :

    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns; all 29 explicit arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :

    ((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns; all 13 explicit arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :

    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8)))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven
    t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven; all 29 explicit outer arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven
    t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              (15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1)))))))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper
    t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper; all 29 explicit outer arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper
    t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenAge; complete body, all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    (110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15) ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              (15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1)))))))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hOld : OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age
    t L W U V R M e g b x z y hpal hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age; all 29 explicit outer arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age
    t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenAge
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

-- Complete public proposition, all 25 explicit arguments.
example
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 28 ≤ K)
    (hModes :
      (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0 ∧
        backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1))
    (hQ6 : Q 6 = 0 ∨ Q 6 = 9)
    (hZ5 : Z 5 = 10) (hZ6 : Z 6 = 9)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 9)
    (hZB7 : backCarry Z (K + 1) 7 = 0)
    (hYB7 : backCarry Y (K + 1) 7 = 0)
    (hA6 : A 6 = 18) (hB6 : B 6 = 10)
    (hG7 : G 7 ≤ 17) (hZ7 : Z 7 = 9) :
    False := by
  exact Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore.lower_eighteen_z_seven_nine_impossible
    P Q Z Y A B G E K U hR hC hK hModes hQ6 hZ5 hZ6 hY5 hY6 hZB7 hYB7 hA6 hB6 hG7 hZ7

#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore.lower_eighteen_z_seven_nine_impossible

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourNineThirdDepartureActual
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorCore
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorActual
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
open Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore
open Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.OriginalEarlierHighLowerEighteenSmallZ; complete predicate body, all 13 explicit arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    (110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15) ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              ((15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1))))) ∧
              columnSum z R 7 ≤ 4)))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.original_earlier_high_lower_eighteen_small_z; complete proposition, all 15 explicit arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.original_earlier_high_lower_eighteen_small_z
    t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.same_supplied_earlier_high_lower_eighteen_small_z; complete proposition, all 29 explicit arguments.
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.same_supplied_earlier_high_lower_eighteen_small_z
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.complete_four_first_hit_unit_four_lower_eighteen_small_z; complete proposition, all 13 explicit arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.complete_four_first_hit_unit_four_lower_eighteen_small_z
    t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.OriginalEarlierHighLowerEighteenSmallZ
#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.original_earlier_high_lower_eighteen_small_z
#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.same_supplied_earlier_high_lower_eighteen_small_z
#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual.complete_four_first_hit_unit_four_lower_eighteen_small_z
