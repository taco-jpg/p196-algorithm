import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenFollowingSix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyTwoOriginalElevenThirteenHigh

/-! The retained original C11 carrier supplies the state-eight phase52 map.
The C.tail=13 branch forces the next actual C cell to be at least15.
Source-only, native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFiftyThreeSeventeenElevenFollowingSix
open PhaseFiftyTwoOriginalElevenThirteenHigh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeOriginalElevenThirteenThird

theorem original_c11_thirteen_third_high
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (h : SeventeenElevenFollowingSixData Q C D E F K R A B X S)
    (hc : C.tail.headD 0=13) :
    15≤C.tail.tail.headD 0 := by
  have hNine : X.tail=9::X.tail.tail ∧
      exitCarry X.tail.tail.reverse 1=0 ∧ C.tail=13::C.tail.tail := by
    rcases h.following_cells with h4|h8|h9
    · have hh := congrArg (fun L : List Nat => L.headD 0) h4.2.2
      simp only [List.headD_cons] at hh
      omega
    · have hh := congrArg (fun L : List Nat => L.headD 0) h8.2.2
      simp only [List.headD_cons] at hh
      omega
    · exact h9
  let U := X.tail.tail
  let J := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
  have hU : bounded U := by
    intro y hy
    apply h.earlier.bounded51_following y
    rw [hNine.1]
    exact List.mem_cons_of_mem 9 hy
  have hUr : exitCarry U.reverse 1=0 := hNine.2.1
  have hUf : exitCarry U 0=1 := by
    simpa only [hNine.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv,U]
      using h.earlier.forward51_following
  have hState : Terminal16State (U++[16,16]) 8 := by
    have hs : Terminal16State (9::(U++[16,16])) 1 := by
      simpa only [hNine.1,List.cons_append,U] using h.earlier.state51_following
    have ht := terminal16_normal_step (U++[16,16]) 1 9 hs (by decide) (by decide)
    simpa only [Nat.reduceSub] using ht
  have hImageWord :
      N152CarrySeparation.NeutralRunInverse.aligned X.tail 0 1=18::J := by
    rw [hNine.1,aligned_cons]
    simp only [hNine.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,U,J]
  have hJ : bounded J := by
    intro y hy
    apply h.earlier.image52_following_bounded y
    rw [hImageWord]
    exact List.mem_cons_of_mem 18 hy
  let q := exitCarry J.reverse 1
  have hq : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun y hy => hJ y (List.mem_reverse.mp hy))
  have hDiv : (18+q)/10=1 := by omega
  have hMod : (18+q)%10=8+q := by omega
  have hMap : paddedScan J 1 1 (8+q) 4=C.tail.tail++[10] := by
    have hh := congrArg List.tail h.earlier.residual52
    simpa only [hImageWord,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,q,hDiv,hMod,hNine.2.2,List.cons_append,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  exact zero_port_state_eight_to_high_fifteen U C.tail.tail hU hJ hUr hUf
    hState hMap

#print axioms original_c11_thirteen_third_high
end PhaseFiftyThreeOriginalElevenThirteenThird
end UniformCapLeftTailDynamics
