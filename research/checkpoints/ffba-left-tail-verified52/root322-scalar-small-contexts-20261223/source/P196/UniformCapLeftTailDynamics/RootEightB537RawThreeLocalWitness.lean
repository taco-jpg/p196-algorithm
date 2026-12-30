import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources

/-! An exact local witness for the remaining original B537 raw3 suffix.
It satisfies the complete phase10/12/14/16/18 maps but fails the required
phase20 terminal16. This is not a ClosingOpeningWholeState, a returning
physical orbit, or a counterexample to P196.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyFourB537ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawThreeLocalWitness

def witnessR : List Nat := [7,5,4,15,10]
def witnessC : List Nat := [5,7,1,2,4]
def witnessT : List Nat := [1,7,7,6,12]
def witnessE : List Nat := [8,8,10,9,9,10]
def witnessTerminalSource : List Nat := [0,14,9,5,5,5,8]
def witnessQ10 : List Nat := [3,8,2,2,1,9,8,4,7,7,0,14,9,5,5]
def witnessQ11 : List Nat := [9,11,10,4,3,10,17,12,11,14]++witnessR
def witnessQ13 : List Nat := [2,4,5,10,16,8,8,13,10,14]++witnessC
def witnessB : List Nat := b537Prefix++witnessT
def witnessQ17 : List Nat := b537EPrefix++witnessE
def witnessQ19 : List Nat := [13,5,13,16,15,6,8,14,7,8,15,9,1,0,2]
def witnessWords : List (List Nat) :=
  [witnessR,witnessC,witnessT,witnessE,witnessTerminalSource,
    witnessQ10,witnessQ11,witnessQ13,witnessB,witnessQ17,witnessQ19,
    N152CarrySeparation.NeutralRunInverse.aligned witnessR 1 1,
    N152CarrySeparation.NeutralRunInverse.aligned witnessC 1 0,
    N152CarrySeparation.NeutralRunInverse.aligned witnessT 1 1,
    N152CarrySeparation.NeutralRunInverse.aligned witnessQ11 1 1,
    N152CarrySeparation.NeutralRunInverse.aligned witnessQ13 0 0,
    N152CarrySeparation.NeutralRunInverse.aligned witnessB 1 1,
    N152CarrySeparation.NeutralRunInverse.aligned witnessQ17 1 1,
    N152CarrySeparation.NeutralRunInverse.aligned witnessQ19 1 0]

theorem witness_words_bounded : ∀ W∈witnessWords, bounded W := by
  intro W hW
  simp only [witnessWords,List.mem_cons,List.not_mem_nil,or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro x hx
    simp [witnessR,witnessC,witnessT,witnessE,witnessTerminalSource,
      witnessQ10,witnessQ11,witnessQ13,witnessB,witnessQ17,witnessQ19,
      b537Prefix,b537EPrefix,N152CarrySeparation.NeutralRunInverse.aligned,digits] at hx
    omega

theorem witness_complete_residual_certificate :
    Terminal16State (witnessR++[10,13]) 7 ∧
    exitCarry witnessR.reverse 1=0 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned witnessR 1 1).reverse 0=1 ∧
    exitCarry witnessC.reverse 0=0 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned witnessC 1 0).reverse 0=1 ∧
    exitCarry witnessT.reverse 1=0 ∧ exitCarry witnessE.reverse 1=0 ∧
    exitCarry witnessR 1=1 ∧ exitCarry witnessC 1=0 ∧ exitCarry witnessT 1=1 ∧
    witnessE.getLastD 0=10 ∧ exitCarry witnessE.dropLast 0=1 ∧
    witnessT.getLastD 0=12 ∧ exitCarry witnessT.dropLast 1=0 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessR 1 1)
      0 0 0 2=witnessC++[4] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessC 1 0)
      0 0 0 8=witnessT++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessT 1 1)
      0 1 (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned witnessT 1 1).reverse 1) 4=witnessE := by
  have hF : bounded witnessTerminalSource :=
    witness_words_bounded witnessTerminalSource (by simp [witnessWords])
  refine ⟨⟨witnessTerminalSource,0,7,hF,by decide,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem witness_complete_phase10_through18_maps :
    paddedScan witnessQ10 0 1 (6+exitCarry witnessQ10.reverse 1) 4=witnessQ11++[10] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessQ11 1 1) 0 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned witnessQ11 1 1).reverse 0) 2=
      witnessQ13++[4] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessQ13 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned witnessQ13 0 0).reverse 0) 8=
      (11::witnessB)++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessB 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned witnessB 1 1).reverse 1) 4=
      witnessQ17 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessQ17 1 1) 0 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned witnessQ17 1 1).reverse 0) 2=
      witnessQ19++[4] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def witnessPhase20Output : List Nat :=
  paddedScan (N152CarrySeparation.NeutralRunInverse.aligned witnessQ19 1 0) 0 0
    (exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned witnessQ19 1 0).reverse 0) 8

theorem witness_phase20_terminal_failure :
    witnessPhase20Output.reverse.headD 0=12 ∧
      ∀ A : List Nat, witnessPhase20Output≠A++[16] := by
  refine ⟨rfl,?_⟩
  intro A hMap
  have hh := congrArg (fun L : List Nat => L.reverse.headD 0) hMap
  have hLeft : witnessPhase20Output.reverse.headD 0=12 := rfl
  have hRight : (A++[16]).reverse.headD 0=16 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons]
  have hBad : (12 : Nat)=16 := hLeft.symm.trans (hh.trans hRight)
  omega

#print axioms witness_words_bounded
#print axioms witness_complete_residual_certificate
#print axioms witness_complete_phase10_through18_maps
#print axioms witness_phase20_terminal_failure
end B537RawThreeLocalWitness
end UniformCapLeftTailDynamics
