import P196.Direct196Nongrowth.KFourTwoTwelveNineJointFourth
import P196.Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

/-!
The new actual ancestry is attached only to image-fourth11/source-third11.
The selected SAME7/5/15/18 witness and the whole old joint record remain literal.
No caller band, replacement source witness, or new Original13 parameter is introduced.
The source-third2 and image-fourth9 branches remain untouched.
SOURCE_ONLY_UNCOMPILED. Three genuine four-coordinate alternatives remain open.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

set_option autoImplicit false
set_option Elab.async false

def SameFiveSevenFourEighteenIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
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
      JointFourteenFourth (columnSum c K) (columnSum a H) (columnSum e N) K N ∧
      (columnSum a H 3 = 11 → columnSum c K 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming ((k - 1) - 1) N e)

#print axioms SameFiveSevenFourEighteenIncoming

def GenuineTwoTwelveNineEighteenIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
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
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourEighteenIncoming (((k - 1) - 1) - 1) N w

#print axioms GenuineTwoTwelveNineEighteenIncoming

theorem supplied_five_seven_four_eighteen_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 6 ≤ k)
    (hIncoming : SameFiveSevenFourJointIncoming k H a) :
    SameFiveSevenFourJointIncoming k H a ∧ SameFiveSevenFourEighteenIncoming k H a := by
  refine ⟨hIncoming, ?_⟩
  rcases hIncoming with
    ⟨c, K, hSource, e, N, he, hStepE, hDigitsE, hNK, hN, hNGE, hPortsE, hJoint⟩
  have hEarlier : columnSum a H 3 = 11 → columnSum c K 2 = 11 →
      GenuineSevenFiveFifteenEighteenIncoming ((k - 1) - 1) N e := by
    intro hW hP
    have hForced := hJoint.2.2.2 hW hP
    rcases hForced with
      ⟨hP1, hP3, hCP4, hBP3, hR0, hR1, hR2, hCR3, hBR3, hR3, hBR4⟩
    exact actual_seven_five_fifteen_eighteen_incoming ((k - 1) - 1) N e
      (by omega) he hR0 hR1 hR2 hR3
  exact ⟨c, K, hSource, e, N, he, hStepE, hDigitsE, hNK, hN, hNGE,
    hPortsE, hJoint, hEarlier⟩

#print axioms supplied_five_seven_four_eighteen_incoming

theorem supplied_two_twelve_nine_eighteen_incoming
    (k H : Nat) (a : Nat → Nat)
    (hPrevious : GenuineTwoTwelveNineJointFourth k H a) :
    GenuineTwoTwelveNineJointFourth k H a ∧ GenuineTwoTwelveNineEighteenIncoming k H a := by
  refine ⟨hPrevious, ?_⟩
  rcases hPrevious with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
      hIncoming, hForced, hUpper, hNine, hJoint⟩
  have hEarlier := supplied_five_seven_four_eighteen_incoming
    (((k - 1) - 1) - 1) N w (by omega) hJoint
  exact ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
    hIncoming, hForced, hUpper, hNine, hJoint, hEarlier.2⟩

#print axioms supplied_two_twelve_nine_eighteen_incoming

end Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
