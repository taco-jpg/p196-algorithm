import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11FourElevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessNineReduction

/-! A second exact Q11 prefix reaches the same complete phase12 residual.
The source tail is retained literally under the prefix-map transport.
No finite-cover claim is made. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open TerminalSixteenExcessNineReduction B581Row107Q11FourElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11ZeroElevenExclusion

def q11ZeroElevenPrefix : List Nat := [9,13,5,13,17,9,3,5,0,11]
def q11ZeroElevenImage (r : Nat) : List Nat := [0,7,12,7,15,9,7,10,1,2+r]

theorem zero_eleven_fixed_aligned (r : Nat) (hr : r≤1) :
    aligned q11ZeroElevenPrefix 1 r=q11ZeroElevenImage r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem zero_eleven_fixed_phase12
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 0≤1) :
    paddedScan (q11ZeroElevenImage r++H) 0 0
      (2+exitCarry (q11ZeroElevenImage r++H).reverse 0) 2=
      [2,7,10,10,13,5,17,8,2,3+r]++
        paddedScan H 0 0 (2+r+exitCarry H.reverse 0) 2 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hHBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hHBits with hs | hs <;>
    simp only [q11ZeroElevenImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem zero_eleven_phase12_same_as_four_eleven
    (K : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1)) :
    paddedScan (aligned (q11ZeroElevenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11ZeroElevenPrefix++K) 1 1).reverse 0) 2=
    paddedScan (aligned (q11FourElevenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourElevenPrefix++K) 1 1).reverse 0) 2 := by
  let r := exitCarry K.reverse 1
  let H := aligned K 1 1
  have hr : r≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hForwardZero : exitCarry q11ZeroElevenPrefix 1=1 := by rfl
  have hForwardFour : exitCarry q11FourElevenPrefix 1=1 := by rfl
  have hImageZero : aligned (q11ZeroElevenPrefix++K) 1 1=
      q11ZeroElevenImage r++H := by
    rw [aligned_append,hForwardZero,zero_eleven_fixed_aligned r hr]
  have hImageFour : aligned (q11FourElevenPrefix++K) 1 1=
      q11FourElevenImage r++H := by
    rw [aligned_append,hForwardFour,four_eleven_fixed_aligned r hr]
  calc
    paddedScan (aligned (q11ZeroElevenPrefix++K) 1 1) 0 0
        (2+exitCarry (aligned (q11ZeroElevenPrefix++K) 1 1).reverse 0) 2=
      paddedScan (q11ZeroElevenImage r++H) 0 0
        (2+exitCarry (q11ZeroElevenImage r++H).reverse 0) 2 :=
      congrArg (fun X : List Nat => paddedScan X 0 0 (2+exitCarry X.reverse 0) 2)
        hImageZero
    _=[2,7,10,10,13,5,17,8,2,3+r]++
        paddedScan H 0 0 (2+r+exitCarry H.reverse 0) 2 :=
      zero_eleven_fixed_phase12 H r hr hu
    _=paddedScan (q11FourElevenImage r++H) 0 0
        (2+exitCarry (q11FourElevenImage r++H).reverse 0) 2 :=
      (four_eleven_fixed_phase12 H r hr hu).symm
    _=paddedScan (aligned (q11FourElevenPrefix++K) 1 1) 0 0
        (2+exitCarry (aligned (q11FourElevenPrefix++K) 1 1).reverse 0) 2 :=
      congrArg (fun X : List Nat => paddedScan X 0 0 (2+exitCarry X.reverse 0) 2)
        hImageFour.symm

theorem zero_eleven_terminal_state_one
    (K : List Nat)
    (hState : Terminal16State ((q11ZeroElevenPrefix++K)++[10,13]) 6) :
    Terminal16State (K++[10,13]) 1 := by
  have h0 : Terminal16State
      (9::13::5::13::17::9::3::5::0::11::(K++[10,13])) 6 := by
    simpa only [q11ZeroElevenPrefix,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  have h1 := terminal16_normal_step
    (13::5::13::17::9::3::5::0::11::(K++[10,13])) 6 9 h0 (by decide) (by decide)
  have h2 : Terminal16State (13::17::9::3::5::0::11::(K++[10,13])) 6 :=
    terminal16_excess_low_step
      (13::17::9::3::5::0::11::(K++[10,13])) 3 5 (by decide) (by decide) h1
  have h3 := terminal16_normal_step
    (17::9::3::5::0::11::(K++[10,13])) 6 13 h2 (by decide) (by decide)
  have h4 : Terminal16State (10::3::5::0::11::(K++[10,13])) 0 :=
    terminal16_excess_nine_reduce (3::5::0::11::(K++[10,13])) 7 h3
  have h5 : Terminal16State (5::0::11::(K++[10,13])) 4 :=
    terminal16_excess_low_step (5::0::11::(K++[10,13])) 0 3
      (by decide) (by decide) h4
  have h6 := terminal16_normal_step
    (0::11::(K++[10,13])) 4 5 h5 (by decide) (by decide)
  have h7 : Terminal16State (11::(K++[10,13])) 10 :=
    terminal16_deficit_step (11::(K++[10,13])) 1 (by decide) h6
  exact terminal16_normal_step (K++[10,13]) 10 11 h7 (by decide) (by decide)

#print axioms zero_eleven_fixed_aligned
#print axioms zero_eleven_fixed_phase12
#print axioms zero_eleven_phase12_same_as_four_eleven
#print axioms zero_eleven_terminal_state_one
end B581Row107Q11ZeroElevenExclusion
end UniformCapLeftTailDynamics
