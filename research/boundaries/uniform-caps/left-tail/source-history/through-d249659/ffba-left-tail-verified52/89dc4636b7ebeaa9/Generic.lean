import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyEightCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyFourTwentySixZeroCut

/-! Attach the complete phase24/26 zero-port obstruction to the SAME
original carry record. The conditional endpoint retains the full original
phase24/26/28 producer and its literal D7 opening. The original theorem
retains the legal-return witness and every original guard.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenPhaseTwentySixCut
open B581Row107U9SevenPhaseTwentyEightCarryPhysical
open B581U9PhaseTwentyFourTwentySixZeroCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical

/-- The exact original carrier rules out simultaneous zero q21 and s27.
Both are actual reverse-inlet1 ports of the named canonical words. -/
theorem original_phase24_phase26_zero_impossible
    (Q : Nat → List Nat) (B : List Nat)
    (hEarlier : U9SevenPhaseTwentyEightCarryOriginalData Q B)
    (X : List Nat)
    (hThree : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X)
    (hqZero : exitCarry ((Q 21).drop 11).reverse 1=0)
    (hsZero : exitCarry ((Q 27).drop 9).reverse 1=0) : False := by
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let W := (Q 27).drop 9
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t := exitCarry U.reverse 1
  let r := exitCarry R.reverse 0
  let u := exitCarry (aligned R 0 0).reverse 0
  have hq : q=0 := hqZero
  obtain ⟨S,hQ25,hqBit,ht,hr,hu,hQ27,hDrop27,hTakeNine,hU,hR,hG,hS,
      hLength24,hLength26,hRState,hURFrame,hURExact,hSState,hRSFrame,hRSExact⟩ :=
    hEarlier.earlier.earlier.earlier.late X hThree
  obtain ⟨T,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW,hImage,hT,
      hLength28,hs,hTState,hWTFrame,hWTExact⟩ :=
    hEarlier.earlier.earlier.late X hThree
  obtain ⟨U0,R0,h19Reverse,hq24,hQ23,hDrop23,hU0,hState23,
      hFrame22,hExact22,hQ25Old,hDrop25,hR0,hLength24Old,htOld,
      hState25Old,hFrame24Old,hExact24Old⟩ :=
    hEarlier.earlier.earlier.earlier.earlier.late X hThree
  have hUCanonical : U0=U := hDrop23.symm
  have hStateU0 : Terminal16State (U0++[13]) (3+q) := hState23
  have hStateU0Zero : Terminal16State (U0++[13]) 3 := by
    simpa only [hq,Nat.add_zero] using hStateU0
  have hStateU : Terminal16State (U++[13]) 3 :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (A++[13]) 3)
      hUCanonical) hStateU0Zero
  have hWWord : W=((6+4*q+2*t+r+1)%10+
      (4+(6+4*q+2*t+r+u)/10))::S :=
    hBridge.trans (congrArg (fun A : List Nat =>
      (u9SevenPhaseTwentySevenPrefix q t r u).drop 9++A) hDrop27)
  have hWState : Terminal16State (W++[16,16]) 5 :=
    hEarlier.earlier.source_terminal X hThree
  change Terminal16State (R++[4,10]) (1+2*q+t) at hRState
  change AlignedPaddedState U (R++[4]) 0 1 0 (1+2*q+t) 2 t at hURFrame
  change paddedScan (aligned U 0 1) 1 0
    (2*q+t+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] at hURExact
  change Terminal16State (S++[16,16])
    (u9SevenPhaseTwentySevenBalance q t r u) at hSState
  change AlignedPaddedState R (S++[16]) 0 0 0
    (u9SevenPhaseTwentySevenBalance q t r u) 8 r at hRSFrame
  change paddedScan (aligned R 0 0) ((6+4*q+2*t+r+1)/10) 0
    ((6+4*q+2*t+r+u)%10) 8=S++[16] at hRSExact
  have hCut : PhaseTwentyFourTwentySixZeroData U R S W t r u := {
    source_bounded := hU
    middle_bounded := hR
    following_bounded := hS
    word27_bounded := hW
    image24_bounded := hURFrame.image_bounded
    image26_bounded := hG
    source_carry := rfl
    middle_carry := rfl
    image_carry := rfl
    source_bit := ht
    middle_bit := hr
    image_bit := hu
    state23 := hStateU
    state25 := by
      simpa only [hq,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hRState
    state27_tail := by
      simpa only [u9SevenPhaseTwentySevenBalance,hq,Nat.mul_zero,
        Nat.add_zero,Nat.zero_add] using hSState
    state27 := hWState
    frame24 := by
      simpa only [hq,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hURFrame
    map24 := by
      simpa only [hq,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hURExact
    frame26 := by
      simpa only [u9SevenPhaseTwentySevenBalance,hq,Nat.mul_zero,
        Nat.add_zero,Nat.zero_add] using hRSFrame
    map26 := by
      simpa only [hq,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hRSExact
    length24 := hLength24
    length26 := hLength26
    word27 := by
      simpa only [hq,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hWWord
    word27_reverse := hsZero }
  exact phase24_phase26_zero_port_impossible U R S W t r u hCut

structure U9SevenPhaseTwentyFourTwentySixZeroOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseTwentyEightCarryOriginalData Q B
  zero_ports_impossible :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      exitCarry ((Q 21).drop 11).reverse 1=0 →
      exitCarry ((Q 27).drop 9).reverse 1=0 → False

theorem closing_b581_row107_u9_seven_phase24_phase26_zero_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseTwentyFourTwentySixZeroOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase28_carry_relation
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2, zero_ports_impossible := ?_ }⟩
  intro X hThree hq hs
  exact original_phase24_phase26_zero_impossible Q B hOld.2.2 X hThree hq hs

#print axioms original_phase24_phase26_zero_impossible
#print axioms closing_b581_row107_u9_seven_phase24_phase26_zero_exclusion
end B581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical
end UniformCapLeftTailDynamics
