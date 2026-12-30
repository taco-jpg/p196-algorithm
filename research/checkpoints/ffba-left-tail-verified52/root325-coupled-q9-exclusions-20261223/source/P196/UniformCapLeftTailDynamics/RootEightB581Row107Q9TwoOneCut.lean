import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorNext

/-! The fixed Q9 [...,2,1] predecessor cut for the second Q11 survivor.
Both original words and the full phase10 terminal remain attached.
The tail reverse bit is derived from the tenth actual output cell.
No inverse graph or filter is evaluated. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107Q11SurvivorNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9TwoOneCut

def q9TwoOnePrefix : List Nat := [11,4,7,13,14,9,6,5,2,1]
def q9TwoOneImage (r : Nat) : List Nat := [3,9,15,7,9,9,13,10,4,2+r]
def q9TwoOneOutput (r : Nat) : List Nat := [9,13,5,13,17,9,3,5,5,6+r]

theorem q9_two_one_fixed_aligned (r : Nat) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned q9TwoOnePrefix 1 r=
      q9TwoOneImage r := by
  have hBit : r=0 ∨ r=1 := by omega
  rcases hBit with rfl | rfl <;> rfl

theorem q9_two_one_fixed_phase10
    (G : List Nat) (r : Nat) (hr : r≤1)
    (hG : exitCarry G.reverse 1≤1) :
    paddedScan (q9TwoOneImage r++G) 0 1
      (6+exitCarry (q9TwoOneImage r++G).reverse 1) 4=
      q9TwoOneOutput r++
        paddedScan G 0 1 (2+r+exitCarry G.reverse 1) 4 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hGBits : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hGBits with hz | hz <;>
    simp only [q9TwoOneImage,q9TwoOneOutput,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hz,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem q9_two_one_terminal_cut
    (H : List Nat)
    (hState : Terminal16State ((q9TwoOnePrefix++H)++[16,16]) 8) :
    Terminal16State (H++[16,16]) 0 := by
  have h0 :
      Terminal16State (11::4::7::13::14::9::6::5::2::1::(H++[16,16])) 8 := by
    simpa only [q9TwoOnePrefix,List.cons_append,List.nil_append] using hState
  have h1 := terminal16_normal_step
    (4::7::13::14::9::6::5::2::1::(H++[16,16])) 8 11 h0
      (by decide) (by decide)
  have h2 := terminal16_normal_step
    (7::13::14::9::6::5::2::1::(H++[16,16])) 3 4 h1
      (by decide) (by decide)
  have h3 := terminal16_normal_step
    (13::14::9::6::5::2::1::(H++[16,16])) 1 7 h2
      (by decide) (by decide)
  have h4 := terminal16_normal_step
    (14::9::6::5::2::1::(H++[16,16])) 6 13 h3
      (by decide) (by decide)
  have h5 := terminal16_normal_step
    (9::6::5::2::1::(H++[16,16])) 7 14 h4
      (by decide) (by decide)
  have h6 := terminal16_normal_step
    (6::5::2::1::(H++[16,16])) 7 9 h5
      (by decide) (by decide)
  have h7 := terminal16_normal_step
    (5::2::1::(H++[16,16])) 2 6 h6
      (by decide) (by decide)
  have h8 := terminal16_normal_step
    (2::1::(H++[16,16])) 4 5 h7
      (by decide) (by decide)
  have h9 := terminal16_normal_step
    (1::(H++[16,16])) 1 2 h8
      (by decide) (by decide)
  exact terminal16_normal_step (H++[16,16]) 1 1 h9 (by decide) (by decide)

theorem q9_two_one_complete_cut
    (H K : List Nat) (hH : bounded H)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 0 1))
    (hTerminal : Terminal16State ((q9TwoOnePrefix++H)++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (q9TwoOnePrefix++H) 1 1)
      0 1 (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (q9TwoOnePrefix++H) 1 1).reverse 1) 4=
      (q11SurvivorSix++K)++[10]) :
    exitCarry H.reverse 1=0 ∧ Terminal16State (H++[16,16]) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned H 0 1)
        0 1 (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1) 4=
        K++[10] := by
  let r := exitCarry H.reverse 1
  let G := N152CarrySeparation.NeutralRunInverse.aligned H 0 1
  have hr : r≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hG : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hImage z (List.mem_reverse.mp hz))
  have hForward : exitCarry q9TwoOnePrefix 1=0 := by rfl
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (q9TwoOnePrefix++H) 1 1=
        q9TwoOneImage r++G := by
    rw [aligned_append,hForward]
    exact congrArg (fun Z : List Nat => Z++G) (q9_two_one_fixed_aligned r hr)
  have hMapped : paddedScan (q9TwoOneImage r++G) 0 1
      (6+exitCarry (q9TwoOneImage r++G).reverse 1) 4=
      (q11SurvivorSix++K)++[10] := by
    simpa only [hAligned] using hMap
  have hEquation :
      (q11SurvivorSix++K)++[10]=
        q9TwoOneOutput r++paddedScan G 0 1 (2+r+exitCarry G.reverse 1) 4 :=
    hMapped.symm.trans (q9_two_one_fixed_phase10 G r hr hG)
  have hTenth : 6=6+r := by
    have hh := congrArg (fun Z : List Nat => (Z.drop 9).headD 0) hEquation
    simpa only [q11SurvivorSix,q9TwoOneOutput,List.cons_append,List.nil_append,
      List.drop,List.headD_cons] using hh
  have hrZero : r=0 := by omega
  have hCancelled :
      q11SurvivorSix++(K++[10])=
        q11SurvivorSix++paddedScan G 0 1 (2+exitCarry G.reverse 1) 4 := by
    simpa only [hrZero,q9TwoOneOutput,q11SurvivorSix,List.append_assoc,
      Nat.add_zero] using hEquation
  exact ⟨hrZero,q9_two_one_terminal_cut H hTerminal,
    (List.append_cancel_left hCancelled).symm⟩

#print axioms q9_two_one_fixed_aligned
#print axioms q9_two_one_fixed_phase10
#print axioms q9_two_one_terminal_cut
#print axioms q9_two_one_complete_cut
end B581Row107Q9TwoOneCut
end UniformCapLeftTailDynamics
