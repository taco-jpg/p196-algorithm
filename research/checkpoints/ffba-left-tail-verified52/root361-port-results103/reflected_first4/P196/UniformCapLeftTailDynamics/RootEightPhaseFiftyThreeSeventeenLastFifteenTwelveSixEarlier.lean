import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyThreeEightFortyNineTwoExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenTwelveSixExclusion

/-! The SAME original last15 history keeps its whole reflected predecessor.
For the actual reflected phase45 prefix[12,6], the existing first-row
producer supplies reflected49 second2. Complete44/46/48 then forces
reflected43 head4 with its exact following port, terminal state and map.
No original caller guard or independent replacement word is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ReflectedFortyNineFourPredecessor
open ReflectedFortyThreeEightFortyNineTwoExclusion
open PhaseFiftyThreeSeventeenLastFifteenFortyFivePredecessor
open PhaseFiftyThreeSeventeenLastFifteenTwelveSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenTwelveSixEarlier

structure SeventeenLastFifteenTwelveSixEarlierData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat) : Prop where
  earlier : SeventeenLastFifteenTwelveSixData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47
  reflected43_four : ∀ R45 : List Nat, A45=12::6::R45 →
    ∃ P43, ReflectedFortyThreeFourData Q M (6::R45) X47 Y47 P43

theorem phase53_last_fifteen_twelve_six_reflected43_four
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M A45 X47 Y47 : List Nat)
    (h : SeventeenLastFifteenFortyFivePredecessorData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47) :
    SeventeenLastFifteenTwelveSixEarlierData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z
      u v r s M A45 X47 Y47 := by
  have hFirst := phase53_last_fifteen_twelve_six_first_row
    Q C D E F K R A B a f J H last57 last63 P T X d c x U V W z Z
    u v r s M A45 X47 Y47 h
  have hFour : ∀ R45 : List Nat, A45=12::6::R45 →
      ∃ P43, ReflectedFortyThreeFourData Q M (6::R45) X47 Y47 P43 := by
    intro R45 hWord
    have hv : v=2 := (hFirst.twelve_six_first_row R45 hWord).1
    have hRaw : ReflectedFourPredecessorData Q 2 M (12::6::R45) X47 Y47 := by
      simpa only [hv,hWord] using h.predecessor
    exact reflected45_twelve_reflected49_two_forces_reflected43_four
      Q M (6::R45) X47 Y47 hRaw
  exact {earlier:=hFirst,reflected43_four:=hFour}

#print axioms phase53_last_fifteen_twelve_six_reflected43_four
end PhaseFiftyThreeSeventeenLastFifteenTwelveSixEarlier
end UniformCapLeftTailDynamics
