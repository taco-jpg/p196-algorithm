import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineEleven
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySixElevenSix

/-! Reusable SAME-history D6 attachment for both C9 and C14 branches.
The complete E11 record and full54/56/58 maps remain.
SOURCE_ONLY_NOT_COMPILED. No C-head premise is added. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFifteenNineEleven PhaseFiftySixElevenSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFifteenNineSix

structure ThirteenFifteenNineSixElevenData
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 D1 : List Nat) : Prop where
  earlier : ThirteenFifteenNineElevenData Q C D E F K X R A B Z T U A1 B1 N P E1
  word55_tail : D=6::D1
  canonical55_following : D1=D.tail
  bounded55_following : bounded D1
  image55_following_bounded : bounded (aligned D1 0 0)
  reverse55_following : exitCarry D1.reverse 0=0
  state55_following : Terminal16State (D1++[10]) 0
  residual56_following : paddedScan (aligned D1 0 0) 1 0
    (2+exitCarry (aligned D1 0 0).reverse 0) 8=E1++[16]

theorem phase55_six_of_fifteen_nine_eleven
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 : List Nat)
    (h : ThirteenFifteenNineElevenData Q C D E F K X R A B Z T U A1 B1 N P E1) :
    ∃ D1, ThirteenFifteenNineSixElevenData Q C D E F K X R A B Z T U A1 B1 N P E1 D1 := by
  have hLate := h.earlier.earlier.earlier.earlier
  have h56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=11::(E1++[16]) := by
    simpa only [Nat.add_zero,h.word57_tail,List.cons_append] using hLate.residual56
  obtain ⟨D1,hWord,hBound,hImageBound,hPort,hFollowingState,hFollowingMap⟩ :=
    phase56_eleven_source_six D E1 hLate.first_bounded hLate.image56_bounded
      hLate.first_state hLate.first_port.symm h56
  have hCanonical : D1=D.tail := by
    have hh := congrArg List.tail hWord
    simpa only [List.tail_cons] using hh.symm
  exact ⟨D1,{
    earlier := h
    word55_tail := hWord
    canonical55_following := hCanonical
    bounded55_following := hBound
    image55_following_bounded := hImageBound
    reverse55_following := hPort
    state55_following := hFollowingState
    residual56_following := hFollowingMap }⟩

#print axioms phase55_six_of_fifteen_nine_eleven
end PhaseSixtyOneThirteenFifteenNineSix
end UniformCapLeftTailDynamics
