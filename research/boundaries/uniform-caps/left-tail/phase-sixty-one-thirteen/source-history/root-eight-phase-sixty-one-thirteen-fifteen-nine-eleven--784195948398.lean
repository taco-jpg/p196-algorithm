import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineEarlierPositive
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyEightSixTwelveEleven

/-! SAME original R15/next9 positive-history attachment of the exact
phase58 E11 restriction. The complete earlier record, actual reverse
outlet, literal state and full following map remain.
SOURCE_ONLY_NOT_COMPILED. No whole next9 exclusion is claimed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
open PhaseSixtyOneThirteenFifteenNineEarlierPositive
open PhaseFiftyEightSixTwelveEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFifteenNineEleven

structure ThirteenFifteenNineElevenData
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 : List Nat) : Prop where
  earlier : ThirteenFifteenNineEarlierPositiveData Q C D E F K X R A B Z T U A1 B1 N P
  word57_tail : E=11::E1
  canonical57_following : E1=E.tail
  bounded57_following : bounded E1
  image57_following_bounded : bounded (aligned E1 1 1)
  reverse57_following : exitCarry E1.reverse 1=0
  state57_following : Terminal16State (E1++[16,16]) 3
  residual58_following : paddedScan (aligned E1 1 1) 0 1
    (3+exitCarry (aligned E1 1 1).reverse 1) 4=12::(T++[10])

theorem phase57_eleven_of_fifteen_nine_earlier_positive
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P : List Nat)
    (h : ThirteenFifteenNineEarlierPositiveData Q C D E F K X R A B Z T U A1 B1 N P) :
    ∃ E1, ThirteenFifteenNineElevenData Q C D E F K X R A B Z T U A1 B1 N P E1 := by
  have hLate := h.earlier.earlier.earlier
  have hState : Terminal16State (E++[16,16]) 8 := by
    simpa only [Nat.add_zero] using hLate.second_state
  have hReverse : exitCarry E.reverse 1=1 := hLate.second_port.symm
  have h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=6::12::(T++[10]) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,h.word59_tail,List.cons_append]
      using hLate.residual58
  obtain ⟨E1,hWord,hBound,hImageBound,hPort,hFollowingState,hFollowingMap⟩ :=
    phase58_six_twelve_earlier_eleven E T hLate.second_bounded
      hLate.image58_bounded hState hReverse h58
  have hCanonical : E1=E.tail := by
    have hh := congrArg List.tail hWord
    simpa only [List.tail_cons] using hh.symm
  exact ⟨E1,{
    earlier := h
    word57_tail := hWord
    canonical57_following := hCanonical
    bounded57_following := hBound
    image57_following_bounded := hImageBound
    reverse57_following := hPort
    state57_following := hFollowingState
    residual58_following := hFollowingMap }⟩

theorem phase61_thirteen_fifteen_nine_phase57_eleven
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat)
    (h : ThirteenPhase59SixSevenData Q C D E F K X R A B)
    (h15 : R.headD 0=15) (h9 : R.tail.headD 0=9)
    (hTail : exitCarry R.tail.reverse 1=0) :
    ∃ Z T U A1 B1 N P E1,
      ThirteenFifteenNineElevenData Q C D E F K X R A B Z T U A1 B1 N P E1 := by
  obtain ⟨Z,T,U,A1,B1,N,P,hPositive⟩ :=
    phase61_thirteen_fifteen_nine_earlier_positive Q C D E F K X R A B
      h h15 h9 hTail
  obtain ⟨E1,hEleven⟩ :=
    phase57_eleven_of_fifteen_nine_earlier_positive
      Q C D E F K X R A B Z T U A1 B1 N P hPositive
  exact ⟨Z,T,U,A1,B1,N,P,E1,hEleven⟩

#print axioms phase57_eleven_of_fifteen_nine_earlier_positive
#print axioms phase61_thirteen_fifteen_nine_phase57_eleven
end PhaseSixtyOneThirteenFifteenNineEleven
end UniformCapLeftTailDynamics
