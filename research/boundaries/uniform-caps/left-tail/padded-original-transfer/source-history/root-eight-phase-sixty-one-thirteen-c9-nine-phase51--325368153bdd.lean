import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenC9NineEleven
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoNineNineFourteenPredecessor

/-! Attach the full phase52 predecessor to the SAME whole C9 history.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseSixtyOneThirteenFifteenNineC9 PhaseSixtyOneThirteenC9NineEleven
open PhaseFiftyTwoNineNineFourteenPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenC9NinePhase51

private theorem positive_head_word (L : List Nat) (n : Nat)
    (hn : 0<n) (h : L.headD 0=n) : L=n::L.tail := by
  cases L with
  | nil =>
    simp only [List.headD_nil] at h
    omega
  | cons a A =>
    simp only [List.headD_cons] at h
    simpa only [List.tail_cons,h]

structure C9NinePhase51Data
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 Y : List Nat) : Prop where
  earlier : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1
  selected_nine : C1.headD 0=9
  head59_following : T.headD 0=11
  complete53_tail : C=9::9::14::C1.tail.tail
  word51_tail : X=5::8::8::Y
  canonical51_remaining : Y=X.drop 3
  bounded51_remaining : bounded Y
  image51_remaining_bounded : bounded (aligned Y 0 1)
  reverse51_remaining : exitCarry Y.reverse 1=0
  forward51_remaining : exitCarry Y 0=1
  nonempty51_remaining : Y≠[]
  state51_remaining : Terminal16State (Y++[16,16]) 0
  residual52_remaining : paddedScan (aligned Y 0 1) 1 1
    (6+exitCarry (aligned Y 0 1).reverse 1) 4=C1.tail.tail++[10]

theorem c9_nine_phase51_predecessor
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 : List Nat)
    (h : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1)
    (hNine : C1.headD 0=9) :
    ∃ Y, C9NinePhase51Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 Y := by
  have hRow := c9_nine_following_forces_eleven
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 h hNine
  have hC1 : C1=9::C1.tail := positive_head_word C1 9 (by decide) hNine
  have hC2 : C1.tail=14::C1.tail.tail :=
    positive_head_word C1.tail 14 (by decide) hRow.2.1
  have hCWord : C=9::9::14::C1.tail.tail := by
    calc
      C=9::C1 := h.word53_tail
      _=9::9::C1.tail := congrArg (List.cons 9) hC1
      _=9::9::14::C1.tail.tail := congrArg (fun L : List Nat => 9::9::L) hC2
  have h51 : SeventeenPhase51PrefixData Q C X :=
    h.earlier.earlier.earlier.earlier.earlier.phase51
  have hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=
      9::9::14::(C1.tail.tail++[10]) := by
    simpa only [hCWord,List.cons_append] using h51.residual52
  obtain ⟨Y,hXWord,hY,hYI,hYr,hYS,hResidual⟩ :=
    phase52_nine_nine_fourteen_predecessor X C1.tail.tail
      h51.bounded51 h51.image52_bounded h51.reverse51 h51.state51 hMap
  have hCanonical : Y=X.drop 3 := by
    simp only [hXWord,List.drop_succ_cons,List.drop_zero]
  have hYForward : exitCarry Y 0=1 := by
    simpa only [hXWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51.forward51
  have hYne : Y≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hYr
    omega
  exact ⟨Y,⟨h,hNine,hRow.1,hCWord,hXWord,hCanonical,hY,hYI,hYr,hYForward,hYne,hYS,hResidual⟩⟩

#print axioms c9_nine_phase51_predecessor
end PhaseSixtyOneThirteenC9NinePhase51
end UniformCapLeftTailDynamics
