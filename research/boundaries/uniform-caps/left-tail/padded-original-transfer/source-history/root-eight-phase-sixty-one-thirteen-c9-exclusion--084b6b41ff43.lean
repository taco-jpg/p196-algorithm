import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoNineNineFourteenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineC9

/-! The SAME original phase48/49/50 and phase52 maps exclude the whole
retained C9 history. Both following rows have second target coefficient
at least6. The complete phase52 predecessor therefore forces a source
prefix5,v with v at least2, which the original phase49 terminal state
and complete phase50 map exclude. No extra actual-arrival premise,
selected-following-row guard, or independently chosen carry is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeThreeLater PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyFourteenThirteenPreimage
open PhaseFiftyTwoNineNineFourteenPredecessor
open PhaseSixtyOneThirteenFifteenNineC9
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenC9Exclusion

theorem phase51_five_large_second_original_history_impossible
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 2≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=5::v::Y) : False := by
  let R : List Nat := (Q 49).drop 2
  have h49 := phase51_prefix_forces_phase49_eight Q C X h51
  have hWord49 : Q 49=7::8::R := h49.word49
  have hR : bounded R := h49.bounded49_tail
  have hReverse : exitCarry R.reverse 0=1 := h49.reverse49_tail
  have hState : Terminal16State ((7::8::R)++[4,10]) 2 := by
    simpa only [hWord49] using h49.phase48.state49
  have hEdge49 := h51.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at hEdge49
  have hAligned50 := phase49_four_aligned (Q 49) (Q 50) hEdge49
  have hReverseEight : exitCarry (8::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hWord50 : Q 50=15::aligned (8::R) 0 0 := by
    calc
      Q 50=aligned (Q 49) 1 0 := hAligned50.2.2
      _=aligned (7::8::R) 1 0 :=
        congrArg (fun W : List Nat => aligned W 1 0) hWord49
      _=15::aligned (8::R) 0 0 := by
        simpa only [hReverseEight,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
          using (aligned_cons 7 (8::R) 1 0)
  have hTail50 : (Q 50).tail=aligned (8::R) 0 0 := by
    simpa only [List.tail_cons] using congrArg List.tail hWord50
  have hEdge50 := h51.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at hEdge50
  have hBound50 : bounded (Q 50) :=
    fun z hz => hEdge50.1 z (List.mem_append_left _ hz)
  have hImage : bounded (aligned (8::R) 0 0) := by
    intro z hz
    exact hBound50 z
      (by simpa only [hWord50] using (List.mem_cons_of_mem 15 hz))
  have hBit : exitCarry (aligned (8::R) 0 0).reverse 0≤1 :=
    exit_bound (aligned (8::R) 0 0).reverse 0 (by decide)
      (fun z hz => hImage z (List.mem_reverse.mp hz))
  have hMod : (15+exitCarry (aligned (8::R) 0 0).reverse 0)%10=
      5+exitCarry (aligned (8::R) 0 0).reverse 0 := by omega
  have hResidual : phase50SevenResidual (aligned (8::R) 0 0) 15=
      (14::13::5::v::Y)++[16] := by
    simpa only [hTail50,hX] using h51.residual50
  have hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::5::v::Y)++[16] := by
    simpa only [phase50SevenResidual,paddedScan,hMod] using hResidual
  exact phase50_original_state_c9_large_second_impossible R Y v hv
    hR hImage hReverse hState hMap

theorem c9_original_history_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 : List Nat)
    (h : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1) :
    False := by
  have h51 : SeventeenPhase51PrefixData Q C X :=
    h.earlier.earlier.earlier.earlier.earlier.phase51
  have hHead : 6≤C1.headD 0 := by
    rcases h.rows53_55_57_following with hNine|hTen
    · simpa only [hNine.1] using (by decide : (6:Nat)≤9)
    · simpa only [hTen.1] using (by decide : (6:Nat)≤10)
  have hC1ne : C1≠[] := by
    intro he
    have hz : (6:Nat)≤0 := by
      simpa only [he,List.headD_nil] using hHead
    exact (by decide : ¬((6:Nat)≤0)) hz
  obtain ⟨c,W,hC1Word⟩ := List.exists_cons_of_ne_nil hC1ne
  have hc : 6≤c := by
    simpa only [hC1Word,List.headD_cons] using hHead
  have hMap52 : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=
      9::c::(W++[10]) := by
    simpa only [h.word53_tail,hC1Word,List.cons_append] using h51.residual52
  obtain ⟨v,Y,hXWord,hv⟩ := phase52_nine_large_second_predecessor
    X (W++[10]) c h51.bounded51 h51.image52_bounded
    h51.reverse51 h51.state51 hMap52 hc
  exact phase51_five_large_second_original_history_impossible Q C X Y v hv h51 hXWord

#print axioms phase51_five_large_second_original_history_impossible
#print axioms c9_original_history_impossible
end PhaseSixtyOneThirteenC9Exclusion
end UniformCapLeftTailDynamics
