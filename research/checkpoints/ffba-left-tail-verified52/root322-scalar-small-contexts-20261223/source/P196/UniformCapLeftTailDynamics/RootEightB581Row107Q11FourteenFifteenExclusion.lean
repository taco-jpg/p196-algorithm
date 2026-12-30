import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut

/-! One exact Q11 prefix is incompatible with the complete phase12 map
and the original Q11 terminal image. The carry belongs to the same tail
in both maps. No prefix-cover hypothesis is used. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseThirteenCommonSixTerminalCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11FourteenFifteenExclusion

def q11FourteenFifteenPrefix : List Nat := [9,13,1,8,7,9,13,14,14,15]
def q11FourteenFifteenImage (r : Nat) : List Nat :=
  [0,7,3,16,15,9,7,10,10,11+r]

theorem fourteen_fifteen_fixed_aligned (r : Nat) (hr : r≤1) :
    aligned q11FourteenFifteenPrefix 1 r=q11FourteenFifteenImage r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem fourteen_fifteen_fixed_phase12
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 0≤1) :
    paddedScan (q11FourteenFifteenImage r++H) 0 0
      (2+exitCarry (q11FourteenFifteenImage r++H).reverse 0) 2=
      [2,7,10,10,13,5,17,8,2,3+r]++
        paddedScan H 1 0 (1+r+exitCarry H.reverse 0) 2 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hHBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hHBits with hs | hs <;>
    simp only [q11FourteenFifteenImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem fourteen_fifteen_same_phase12_source_one
    (K C : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1))
    (hMap : paddedScan (aligned (q11FourteenFifteenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourteenFifteenPrefix++K) 1 1).reverse 0) 2=C++[4])
    (hC10 : C.take 10=q13B581Row107) :
    exitCarry K.reverse 1=1 := by
  let r := exitCarry K.reverse 1
  let H := aligned K 1 1
  have hr : r≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hForward : exitCarry q11FourteenFifteenPrefix 1=1 := by rfl
  have hImage : aligned (q11FourteenFifteenPrefix++K) 1 1=
      q11FourteenFifteenImage r++H := by
    rw [aligned_append,hForward,fourteen_fifteen_fixed_aligned r hr]
  have hMapImage : paddedScan (q11FourteenFifteenImage r++H) 0 0
      (2+exitCarry (q11FourteenFifteenImage r++H).reverse 0) 2=C++[4] := by
    simpa only [hImage] using hMap
  have hNormalized := fourteen_fifteen_fixed_phase12 H r hr hu
  rw [hMapImage] at hNormalized
  have hCsplit : C=q13B581Row107++C.drop 10 := by
    rw [←hC10,List.take_append_drop]
  rw [hCsplit] at hNormalized
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hNormalized
  have hScalar : 4=3+r := by
    simpa only [q13B581Row107,List.append_assoc,List.cons_append,
      List.nil_append,List.drop,List.headD_cons] using hLast
  change r=1
  omega

theorem fourteen_fifteen_terminal_excess_five
    (K : List Nat)
    (hState : Terminal16State ((q11FourteenFifteenPrefix++K)++[10,13]) 6) :
    Terminal16State (15::(K++[10,13])) 5 := by
  have h0 : Terminal16State
      (9::13::1::8::7::9::13::14::14::15::(K++[10,13])) 6 := by
    simpa only [q11FourteenFifteenPrefix,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  have h1 := terminal16_normal_step
    (13::1::8::7::9::13::14::14::15::(K++[10,13])) 6 9 h0 (by decide) (by decide)
  have h2 : Terminal16State (8::7::9::13::14::14::15::(K++[10,13])) 2 :=
    terminal16_excess_low_step
      (8::7::9::13::14::14::15::(K++[10,13])) 3 1 (by decide) (by decide) h1
  have h3 := terminal16_normal_step
    (7::9::13::14::14::15::(K++[10,13])) 2 8 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step
    (9::13::14::14::15::(K++[10,13])) 6 7 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step
    (13::14::14::15::(K++[10,13])) 1 9 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step
    (14::14::15::(K++[10,13])) 8 13 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step
    (14::15::(K++[10,13])) 5 14 h6 (by decide) (by decide)
  exact terminal16_normal_step
    (15::(K++[10,13])) 9 14 h7 (by decide) (by decide)

theorem fourteen_fifteen_complete_map_impossible
    (K C : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1))
    (hMap : paddedScan (aligned (q11FourteenFifteenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourteenFifteenPrefix++K) 1 1).reverse 0) 2=C++[4])
    (hC10 : C.take 10=q13B581Row107)
    (hState : Terminal16State ((q11FourteenFifteenPrefix++K)++[10,13]) 6) :
    False := by
  have hSource := fourteen_fifteen_same_phase12_source_one K C hK hH hMap hC10
  have hExcess := fourteen_fifteen_terminal_excess_five K hState
  have hTail : bounded (K++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hK x hx
    · simp only [List.mem_cons,List.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
  have hReverse : exitCarry (K++[10,13]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hSource
  exact terminal16_excess_reverse_impossible (K++[10,13]) 5 hExcess hTail hReverse

#print axioms fourteen_fifteen_fixed_aligned
#print axioms fourteen_fifteen_fixed_phase12
#print axioms fourteen_fifteen_same_phase12_source_one
#print axioms fourteen_fifteen_terminal_excess_five
#print axioms fourteen_fifteen_complete_map_impossible
end B581Row107Q11FourteenFifteenExclusion
end UniformCapLeftTailDynamics
