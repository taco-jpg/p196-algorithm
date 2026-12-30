import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorNext
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteen

/-! The exact Q9 [4,13] cut into original Q11 survivorFive.
The full terminal excess13 marker and [16,16] suffix remain attached.
No natural state is assigned to the bare signed-minus-one tail.
No inverse graph or filter is evaluated. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9FourThirteenCut

def q9FourThirteenImage (r : Nat) : List Nat := [3,9,15,7,9,9,13,10,9,6+r]
def q9FourThirteenOutput (r : Nat) : List Nat := [9,13,5,13,17,9,3,5,0,16+r]

theorem q9_four_thirteen_fixed_aligned (r : Nat) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned q9FourThirteenPrefix 1 r=
      q9FourThirteenImage r := by
  have hBit : r=0 ∨ r=1 := by omega
  rcases hBit with rfl | rfl <;> rfl

theorem q9_four_thirteen_fixed_phase10
    (G : List Nat) (r : Nat) (hr : r≤1)
    (hG : exitCarry G.reverse 1≤1) :
    paddedScan (q9FourThirteenImage r++G) 0 1
      (6+exitCarry (q9FourThirteenImage r++G).reverse 1) 4=
      q9FourThirteenOutput r++
        paddedScan G 0 1 (6+r+exitCarry G.reverse 1) 4 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hGBits : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hGBits with hz | hz <;>
    simp only [q9FourThirteenImage,q9FourThirteenOutput,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hz,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem q9_four_thirteen_terminal_cut
    (H : List Nat)
    (hState : Terminal16State ((q9FourThirteenPrefix++H)++[16,16]) 8) :
    Terminal16State (13::(H++[16,16])) 3 := by
  have h0 :
      Terminal16State (11::4::7::13::14::9::6::5::4::13::(H++[16,16])) 8 := by
    simpa only [q9FourThirteenPrefix,List.cons_append,List.nil_append] using hState
  have h1 := terminal16_normal_step
    (4::7::13::14::9::6::5::4::13::(H++[16,16])) 8 11 h0
      (by decide) (by decide)
  have h2 := terminal16_normal_step
    (7::13::14::9::6::5::4::13::(H++[16,16])) 3 4 h1
      (by decide) (by decide)
  have h3 := terminal16_normal_step
    (13::14::9::6::5::4::13::(H++[16,16])) 1 7 h2
      (by decide) (by decide)
  have h4 := terminal16_normal_step
    (14::9::6::5::4::13::(H++[16,16])) 6 13 h3
      (by decide) (by decide)
  have h5 := terminal16_normal_step
    (9::6::5::4::13::(H++[16,16])) 7 14 h4
      (by decide) (by decide)
  have h6 := terminal16_normal_step
    (6::5::4::13::(H++[16,16])) 7 9 h5
      (by decide) (by decide)
  have h7 := terminal16_normal_step
    (5::4::13::(H++[16,16])) 2 6 h6
      (by decide) (by decide)
  have h8 := terminal16_normal_step
    (4::13::(H++[16,16])) 4 5 h7
      (by decide) (by decide)
  exact terminal16_normal_step (13::(H++[16,16])) 1 4 h8
    (by decide) (by decide)

theorem q9_four_thirteen_complete_cut
    (H K : List Nat) (hH : bounded H)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 1 1))
    (hTerminal : Terminal16State ((q9FourThirteenPrefix++H)++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (q9FourThirteenPrefix++H) 1 1)
      0 1 (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (q9FourThirteenPrefix++H) 1 1).reverse 1) 4=
      (q11SurvivorFive++K)++[10]) :
    exitCarry H.reverse 1=0 ∧ Terminal16State (13::(H++[16,16])) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned H 1 1)
        0 1 (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 1) 4=
        K++[10] := by
  let r := exitCarry H.reverse 1
  let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
  have hr : r≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hG : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hImage z (List.mem_reverse.mp hz))
  have hForward : exitCarry q9FourThirteenPrefix 1=1 := by rfl
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (q9FourThirteenPrefix++H) 1 1=
        q9FourThirteenImage r++G := by
    rw [aligned_append,hForward]
    exact congrArg (fun Z : List Nat => Z++G) (q9_four_thirteen_fixed_aligned r hr)
  have hMapped : paddedScan (q9FourThirteenImage r++G) 0 1
      (6+exitCarry (q9FourThirteenImage r++G).reverse 1) 4=
      (q11SurvivorFive++K)++[10] := by
    simpa only [hAligned] using hMap
  have hEquation :
      (q11SurvivorFive++K)++[10]=
        q9FourThirteenOutput r++paddedScan G 0 1 (6+r+exitCarry G.reverse 1) 4 :=
    hMapped.symm.trans (q9_four_thirteen_fixed_phase10 G r hr hG)
  have hTenth : 16=16+r := by
    have hh := congrArg (fun Z : List Nat => (Z.drop 9).headD 0) hEquation
    simpa only [q11SurvivorFive,q9FourThirteenOutput,List.cons_append,List.nil_append,
      List.drop,List.headD_cons] using hh
  have hrZero : r=0 := by omega
  have hCancelled :
      q11SurvivorFive++(K++[10])=
        q11SurvivorFive++paddedScan G 0 1 (6+exitCarry G.reverse 1) 4 := by
    simpa only [hrZero,q9FourThirteenOutput,q11SurvivorFive,List.append_assoc,
      Nat.add_zero] using hEquation
  exact ⟨hrZero,q9_four_thirteen_terminal_cut H hTerminal,
    (List.append_cancel_left hCancelled).symm⟩

#print axioms q9_four_thirteen_fixed_aligned
#print axioms q9_four_thirteen_fixed_phase10
#print axioms q9_four_thirteen_terminal_cut
#print axioms q9_four_thirteen_complete_cut
end B581Row107Q9FourThirteenCut
end UniformCapLeftTailDynamics
