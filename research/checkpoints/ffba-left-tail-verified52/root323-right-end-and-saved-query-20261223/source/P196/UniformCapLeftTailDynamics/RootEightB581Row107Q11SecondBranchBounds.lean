import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessNineReduction

/-! Terminal constraints on the five extra source words in original
Q11 query642. The complete unknown suffix remains attached. The raw
saved cover is a separate obligation. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessNineReduction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11SecondBranchBounds

def q11SecondBranchSeven : List Nat := [9,13,5,13,17,9,3]
def q11SecondBranchZero : List Nat := [9,13,5,13,17,9,3,0]
def q11SecondBranchFiveFiveOne : List Nat := [9,13,5,13,17,9,3,5,5,1]

theorem second_branch_terminal_cut
    (K : List Nat)
    (hState : Terminal16State ((q11SecondBranchSeven++K)++[10,13]) 6) :
    Terminal16State (K++[10,13]) 4 := by
  have h0 : Terminal16State (9::13::5::13::17::9::3::(K++[10,13])) 6 := by
    simpa only [q11SecondBranchSeven,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  have h1 := terminal16_normal_step
    (13::5::13::17::9::3::(K++[10,13])) 6 9 h0 (by decide) (by decide)
  have h2 : Terminal16State (13::17::9::3::(K++[10,13])) 6 :=
    terminal16_excess_low_step (13::17::9::3::(K++[10,13])) 3 5
      (by decide) (by decide) h1
  have h3 := terminal16_normal_step
    (17::9::3::(K++[10,13])) 6 13 h2 (by decide) (by decide)
  have h4 := terminal16_excess_nine_reduce (3::(K++[10,13])) 7 h3
  exact terminal16_excess_low_step (K++[10,13]) 0 3
    (by decide) (by decide) h4

theorem second_branch_eighth_zero_impossible
    (K : List Nat)
    (hState : Terminal16State ((q11SecondBranchZero++K)++[10,13]) 6) :
    False := by
  have hSeven : Terminal16State ((q11SecondBranchSeven++(0::K))++[10,13]) 6 := by
    simpa only [q11SecondBranchSeven,q11SecondBranchZero,
      List.cons_append,List.nil_append] using hState
  have hCut := second_branch_terminal_cut (0::K) hSeven
  have hLower := (terminal16_head_bounds ((0::K)++[10,13]) 4 hCut).1
  simp only [List.cons_append,List.headD_cons] at hLower
  omega

theorem second_branch_five_five_one_impossible
    (K : List Nat)
    (hState : Terminal16State ((q11SecondBranchFiveFiveOne++K)++[10,13]) 6) :
    False := by
  have hSeven :
      Terminal16State ((q11SecondBranchSeven++(5::5::1::K))++[10,13]) 6 := by
    simpa only [q11SecondBranchSeven,q11SecondBranchFiveFiveOne,
      List.cons_append,List.nil_append] using hState
  have hCut : Terminal16State (5::5::1::(K++[10,13])) 4 := by
    simpa only [List.cons_append] using
      second_branch_terminal_cut (5::5::1::K) hSeven
  have hOne := terminal16_normal_step
    (5::1::(K++[10,13])) 4 5 hCut (by decide) (by decide)
  have hFour := terminal16_normal_step
    (1::(K++[10,13])) 1 5 hOne (by decide) (by decide)
  have hLower := (terminal16_head_bounds (1::(K++[10,13])) 4 hFour).1
  simp only [List.cons_append,List.headD_cons] at hLower
  omega

#print axioms second_branch_terminal_cut
#print axioms second_branch_eighth_zero_impossible
#print axioms second_branch_five_five_one_impossible
end B581Row107Q11SecondBranchBounds
end UniformCapLeftTailDynamics
