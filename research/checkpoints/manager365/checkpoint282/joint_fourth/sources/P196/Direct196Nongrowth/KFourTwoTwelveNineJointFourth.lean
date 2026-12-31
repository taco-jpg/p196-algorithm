import P196.Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
import P196.Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

/-!
Joint fourth-column restrictions through the SAME growing head14 source and its actual predecessor.
The retained source-third11 bound is at most11; image-fourth12 forces source-third2.
The actual mixed2/11 predecessor improves the image bound to10.
Image-fourth11 with source-third11 forces the exact earlier7/5/15/18 row and reflected cut4=1.
Whole supplied records, original clocks, all four source-prefix choices, and every other branch remain.
SOURCE_ONLY_UNCOMPILED. No new Original13 wrapper, table lookup, or actual occurrence claim.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineJointFourth

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

set_option autoImplicit false
set_option Elab.async false

def JointFourteenFourth (p q r : Nat → Nat) (K N : Nat) : Prop :=
  (p 2 = 11 → q 3 ≤ 11) ∧
    (q 3 = 12 →
      p 2 = 2 ∧ p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 1 ∧ backCarry p K 4 = 1) ∧
    (p 1 = 2 → p 2 = 11 → q 3 ≤ 10) ∧
    (q 3 = 11 → p 2 = 11 →
      p 1 = 11 ∧ p 3 = 18 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1 ∧
        r 0 = 7 ∧ r 1 = 5 ∧ r 2 = 15 ∧
        carry r 3 = 1 ∧ backCarry r N 3 = 1 ∧
        r 3 = 18 ∧ backCarry r N 4 = 1)

#print axioms JointFourteenFourth

def SameFiveSevenFourJointIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K)) ∧
    K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    columnSum a H 3 ≤ 12) ∧
    ∃ (e : Nat → Nat) (N : Nat),
      Canonical (orbit 196 ((k - 1) - 1)) e N ∧
      step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
      SameIncomingDigits e c N K ∧ N = K ∧ 4 ≤ N ∧
      carry (columnSum e N) N = 0 ∧
      SevenFourteenIncomingPorts (columnSum e N) (columnSum c K) N ∧
      JointFourteenFourth (columnSum c K) (columnSum a H) (columnSum e N) K N

#print axioms SameFiveSevenFourJointIncoming

def GenuineTwoTwelveNineJointFourth (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    ∃ (v : Nat → Nat) (J : Nat),
      (Canonical (orbit 196 ((k - 1) - 1)) v J ∧
        step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
        SameIncomingDigits v c J K ∧ J + 1 = K ∧ 4 ≤ J ∧
        carry (columnSum v J) J = 1 ∧
        TenFourteenNineIncomingPorts (columnSum v J) (columnSum c K) J) ∧
      ∃ (w : Nat → Nat) (N : Nat),
        (Canonical (orbit 196 (((k - 1) - 1) - 1)) w N ∧
          step (orbit 196 (((k - 1) - 1) - 1)) = orbit 196 ((k - 1) - 1) ∧
          SameIncomingDigits w v N J ∧ N = J ∧ 4 ≤ N ∧
          carry (columnSum w N) N = 0 ∧
          FiveSevenFourIncomingPorts (columnSum w N) (columnSum v J) N) ∧
        100 ≤ ((((k - 1) - 1) - 1) - 1) ∧
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourGrowingIncoming (((k - 1) - 1) - 1) N w ∧
        columnSum w N 3 ≤ 12 ∧
        (columnSum v J 3 = 9 →
          columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
            carry (columnSum w N) 4 = 0) ∧
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w

#print axioms GenuineTwoTwelveNineJointFourth

theorem retained_fourth_by_third
    (p q : Nat → Nat) (K : Nat)
    (hPorts : FourteenTwoElevenIncomingPorts p q K) :
    (p 2 = 11 → q 3 ≤ 11) ∧ (q 3 = 12 → p 2 = 2) := by
  rcases hPorts with
    ⟨hZero, hOne, hSecond, hThird, hBackThree, hBackFour, hReflected,
      hForward, hBalance, hUpper, hNine, hEleven, hTwelve⟩
  have hThirdOne : p 2 = 11 → carry p 3 = 1 := by
    intro hP
    rcases hThird with hLow | hHigh
    · omega
    · exact hHigh.2.1
  refine ⟨?_, ?_⟩
  · intro hP
    have hOne := hThirdOne hP
    by_cases hQ : q 3 = 12
    · have hZero := (hTwelve hQ).2.1
      omega
    · omega
  · intro hQ
    have hZero := (hTwelve hQ).2.1
    rcases hThird with hLow | hHigh
    · exact hLow.1
    · omega

#print axioms retained_fourth_by_third

private theorem joint_fourth
    (p q r : Nat → Nat) (K N : Nat)
    (hPorts : FourteenTwoElevenIncomingPorts p q K)
    (hEarlier : SevenFourteenIncomingPorts r p N) :
    JointFourteenFourth p q r K N := by
  have hBase := retained_fourth_by_third p q K hPorts
  rcases hPorts with
    ⟨hZero, hOne, hSecond, hThird, hBackThree, hBackFour, hReflected,
      hForward, hBalance, hUpper, hNine, hEleven, hTwelve⟩
  rcases hEarlier with
    ⟨hRZero, hRCOne, hRCTwo, hRBOne, hCases, hRBound, hRBFour,
      hRCFour, hRRThree, hRBalance, hRestriction, hEarlierHigh⟩
  have hThirdOne : p 2 = 11 → carry p 3 = 1 := by
    intro hP
    rcases hThird with hLow | hHigh
    · omega
    · exact hHigh.2.1
  refine ⟨hBase.1, ?_, ?_, ?_⟩
  · intro hQ
    exact ⟨hBase.2 hQ, hTwelve hQ⟩
  · intro hP1 hP2
    have hPBound := hRestriction hP1 hP2
    have hQBound := hBase.1 hP2
    have hOne := hThirdOne hP2
    by_cases hQ : q 3 = 11
    · rcases hEleven hQ with hLow | hHigh
      · omega
      · omega
    · omega
  · intro hQ hP2
    have hOne := hThirdOne hP2
    have hHighPorts :
        p 3 = 18 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1 := by
      rcases hEleven hQ with hLow | hHigh
      · omega
      · exact hHigh
    have hR := hEarlierHigh hP2 hHighPorts.1
    rcases hR with ⟨hP1, hR1, hR2, hRC3, hRB3, hR3, hRB4⟩
    exact ⟨hP1, hHighPorts.1, hHighPorts.2.1, hHighPorts.2.2,
      hRZero, hR1, hR2, hRC3, hRB3, hR3, hRB4⟩

theorem supplied_five_seven_four_joint_fourth
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (hIncoming : SameFiveSevenFourGrowingIncoming k H a) :
    SameFiveSevenFourGrowingIncoming k H a ∧ SameFiveSevenFourJointIncoming k H a := by
  refine ⟨hIncoming, ?_⟩
  rcases hIncoming with
    ⟨c, K, hc, hStep, hDigits, hModes, hWidth, hRoom, hGrow, hPorts, hUpper⟩
  have hP1 : columnSum c K 1 = 2 ∨ columnSum c K 1 = 11 := by
    rcases hPorts.2.2.1 with hLow | hHigh
    · exact Or.inl hLow.1
    · exact Or.inr hHigh.1
  have hP2 : columnSum c K 2 = 2 ∨ columnSum c K 2 = 11 := by
    rcases hPorts.2.2.2.1 with hLow | hHigh
    · exact Or.inl hLow.1
    · exact Or.inr hHigh.1
  have hEarlier := actual_fourteen_two_eleven_incoming (k - 1) K c (by omega)
    hc hPorts.1 hP1 hP2
  rcases hEarlier with ⟨e, N, he, hStepE, hDigitsE, hNK, hN, hNGE, hEarlierPorts⟩
  have hJoint := joint_fourth (columnSum c K) (columnSum a H) (columnSum e N)
    K N hPorts hEarlierPorts
  exact ⟨c, K,
    ⟨hc, hStep, hDigits, hModes, hWidth, hRoom, hGrow, hPorts, hUpper⟩,
    e, N, he, hStepE, hDigitsE, hNK, hN, hNGE, hEarlierPorts, hJoint⟩

#print axioms supplied_five_seven_four_joint_fourth

theorem supplied_two_twelve_nine_joint_fourth
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineFourthRefinement k H a) :
    GenuineTwoTwelveNineFourthRefinement k H a ∧ GenuineTwoTwelveNineJointFourth k H a := by
  refine ⟨hPrevious, ?_⟩
  rcases hPrevious with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
      hIncoming, hForced, hUpper, hNine⟩
  have hJoint := supplied_five_seven_four_joint_fourth
    (((k - 1) - 1) - 1) N w (by omega) hForced
  exact ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
    hIncoming, hForced, hUpper, hNine, hJoint.2⟩

#print axioms supplied_two_twelve_nine_joint_fourth

end Direct196Nongrowth.KFourTwoTwelveNineJointFourth
