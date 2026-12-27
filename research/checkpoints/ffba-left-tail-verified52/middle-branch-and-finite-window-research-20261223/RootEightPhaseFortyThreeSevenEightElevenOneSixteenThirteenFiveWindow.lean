import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
import P196.UniformCapLeftTailDynamics.DomainData

/-! A fixed finite local certificate for the selected o13/t5 words.
The witness satisfies the displayed phase41--53 slice and three complete
local source records. Its phase41 suffix head is1, so it fails the existing
phase40 lower bound4. No ReturningLeftCap, First228 or original entry is
asserted. This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow

def witnessB : List Nat := [2,1,17,3,9,8,17]
def witnessM : List Nat := [9,3,2,1,17,3,9,8,17]
def witnessV : List Nat := [3,9,11,12,17,16]
def witnessC : List Nat := [7,9,3,6,16,14]
def witnessJ : List Nat := [9,16,12,9,13,12,10]
def witnessE : List Nat := [9,13,6,0,8,6,2]
def witnessS : List Nat := [8,4,10,6,8,14,8]
def witnessD : List Nat := [17,9,0,13,17,8,17]
def witnessC50 : List Nat := [12,7,10,4,12,16,16]
def witnessF : List Nat := [4,16,0,10,5,14,14]
def witnessH : List Nat := [11,11,7,1,6,10,10]
def witnessL : List Nat := [9,11,10,10,8,1,9,14,8]
def witnessN42 : List Nat := [3,8,2,17,0,1,8,15,2]
def witnessC41 : List Nat := [1,14,0,18,9,10,3,17,10]

def windowWitnessQ : Nat → List Nat
  | 41 => 10::7::witnessC41
  | 42 => 1::15::witnessN42
  | 43 => 6::7::witnessL
  | 44 => 12::15::witnessM
  | 45 => 8::9::5::13::5::witnessV
  | 46 => (18::11::6::11::witnessC)++[14]
  | 47 => 16::11::8::8::witnessJ
  | 48 => 14::3::17::17::witnessE
  | 49 => 7::8::11::16::witnessS
  | 50 => 15::17::3::13::witnessD
  | 51 => 7::14::11::7::witnessC50
  | 52 => 15::9::3::16::witnessF
  | 53 => 9::5::13::10::witnessH
  | _ => []

def SelectedPredecessorSlice (Q : Nat → List Nat) : Prop :=
  ∃ C N L M : List Nat,
    Q 41=10::7::C ∧ Q 42=1::15::N ∧ Q 43=6::7::L ∧ Q 44=12::15::M ∧
    bounded C ∧ bounded N ∧ bounded L ∧ bounded M ∧
    C≠[] ∧ N≠[] ∧ L≠[] ∧ M≠[] ∧
    exitCarry C 0=1 ∧ exitCarry C.reverse 1=0 ∧ N=aligned C 0 1 ∧
    phase42AfterFifteen N=L++[4] ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=1 ∧ M=aligned L 0 0 ∧
    M.headD 0=9 ∧ exitCarry M.reverse 0=0

def WindowTerminalDomains (Q : Nat → List Nat) : Prop :=
  (Q 41).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 41 ∧
  (Q 42).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 42 ∧
  (Q 43).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 43 ∧
  (Q 44).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 44 ∧
  (Q 45).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 45 ∧
  (Q 46).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 46 ∧
  (Q 47).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 47 ∧
  (Q 48).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 48 ∧
  (Q 49).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 49 ∧
  (Q 50).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 50 ∧
  (Q 51).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 51 ∧
  (Q 52).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 52 ∧
  (Q 53).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 53

def LocalSelectedWindow (Q : Nat → List Nat) : Prop :=
  SelectedPredecessorSlice Q ∧ SevenSevenEarlierTrace Q ∧
    SixteenRemainingTrace Q ∧ SixteenPhase44Trace Q ∧
    ElevenOneSixteenTrace Q ∧ WindowTerminalDomains Q

/-- Every concrete source and suffix is bounded and nonempty. -/
theorem witness_bounds_nonempty :
    bounded witnessB ∧ bounded witnessM ∧ bounded witnessV ∧ bounded witnessC ∧
    bounded witnessJ ∧ bounded witnessE ∧ bounded witnessS ∧ bounded witnessD ∧
    bounded witnessC50 ∧ bounded witnessF ∧ bounded witnessH ∧
    bounded witnessL ∧ bounded witnessN42 ∧ bounded witnessC41 ∧
    witnessB≠[] ∧ witnessM≠[] ∧ witnessV≠[] ∧ witnessC≠[] ∧ witnessJ≠[] ∧
    witnessE≠[] ∧ witnessS≠[] ∧ witnessD≠[] ∧ witnessC50≠[] ∧
    witnessF≠[] ∧ witnessH≠[] ∧ witnessL≠[] ∧ witnessN42≠[] ∧ witnessC41≠[] := by
  simp only [bounded] <;> decide

/-- These are the full selected residuals, including every terminal
coefficient. No prefix-only replacement is used. -/
theorem witness_complete_selected_cuts :
    witnessM=9::3::witnessB ∧
    sevenFollowingResidual witnessM 1=(5::13::5::witnessV)++[16] ∧
    thirteenPhase44Tail witnessB=(5::witnessV)++[16] ∧
    witnessC=aligned witnessV 0 1 ∧
    witnessJ=sixteenInnerPhase46 11 witnessC ∧
    witnessE=aligned witnessJ 0 1 ∧
    sixteenInnerPhase48 witnessE=witnessS++[4] ∧
    witnessD=aligned witnessS 1 0 ∧
    sixteenPhase50Suffix witnessD=witnessC50++[16] ∧
    witnessF=aligned witnessC50 0 1 ∧
    sixteenPhase52Suffix 1 witnessF=witnessH++[10] ∧
    sevenPhase46Residual (11::6::11::witnessC) 1 0=11::8::8::witnessJ ∧
    sevenPhase48Residual (3::17::17::witnessE) 14=(8::11::16::witnessS)++[4] ∧
    phase50SevenResidual (17::3::13::witnessD) 15=(14::11::7::witnessC50)++[16] ∧
    phase52FifteenResidual (9::3::16::witnessF)=(5::13::10::witnessH)++[10] := by
  decide

/-- The original q, k and r are respectively1,0,1. Their complete
prefix outlets and the final q-dependent condition are explicit. -/
theorem witness_actual_ports :
    witnessM.headD 0=9 ∧ exitCarry witnessM.reverse 0=0 ∧
    exitCarry witnessV 0=1 ∧ exitCarry witnessV.reverse 1=0 ∧
    exitCarry witnessJ 0=1 ∧ exitCarry witnessJ.reverse 1=1 ∧
    exitCarry witnessS 1=0 ∧ exitCarry witnessS.reverse 0=0 ∧
    exitCarry witnessC50.reverse 1=1 ∧ exitCarry witnessF.reverse 1=0 ∧
    exitCarry witnessH.reverse 1=1 ∧
    exitCarry (13::witnessD).reverse 0=1 ∧
    exitCarry (16::witnessF).reverse 1=1 ∧ exitCarry witnessH 1=1 ∧
    exitCarry (10::witnessH).reverse 1=1 := by
  decide

theorem witness_predecessor_slice : SelectedPredecessorSlice windowWitnessQ := by
  refine ⟨witnessC41,witnessN42,witnessL,witnessM,?_⟩
  simp only [bounded] <;> decide

/-- The entire earlier trace is instantiated on the identical actual
phase43--49 words, including every length and carry field. -/
theorem witness_seven_earlier : SevenSevenEarlierTrace windowWitnessQ := by
  refine ⟨witnessL,witnessM,5::13::5::witnessV,11::6::11::witnessC,
    11::8::8::witnessJ,3::17::17::witnessE,8::11::16::witnessS,?_⟩
  simp only [bounded] <;> decide

theorem witness_sixteen_remaining : SixteenRemainingTrace windowWitnessQ := by
  refine ⟨13,5,6,11,witnessV,witnessC,witnessJ,witnessE,witnessS,?_⟩
  simp only [bounded,SixteenPhase45DeepRows] <;> decide

theorem witness_sixteen_phase44 : SixteenPhase44Trace windowWitnessQ := by
  constructor
  · simp only [SixteenPhase44ActualRows,SixteenPhase45Phase44Rows] <;> decide
  · intro h13
    refine ⟨witnessM,witnessB,witnessV,?_⟩
    simp only [bounded] <;> decide

theorem witness_original_sixteen : ElevenOneSixteenTrace windowWitnessQ := by
  refine ⟨witnessS,witnessD,witnessC50,witnessF,witnessH,1,0,1,?_⟩
  simp only [bounded] <;> decide

theorem witness_terminal_domains : WindowTerminalDomains windowWitnessQ := by
  simp only [WindowTerminalDomains] <;> decide

theorem witness_local_selected_window : LocalSelectedWindow windowWitnessQ := by
  exact ⟨witness_predecessor_slice,witness_seven_earlier,witness_sixteen_remaining,
    witness_sixteen_phase44,witness_original_sixteen,witness_terminal_domains⟩

/-- The existing phase40 producer requires at least4 on this same
Q41 suffix. The concrete local witness fails that requirement. -/
theorem witness_failed_phase40_lower :
    (windowWitnessQ 41).tail.tail.headD 0=1 ∧
      ¬(4≤(windowWitnessQ 41).tail.tail.headD 0) := by
  decide

theorem local_selected_window_does_not_supply_phase40_lower :
    ¬(∀ Q : Nat → List Nat, LocalSelectedWindow Q → 4≤(Q 41).tail.tail.headD 0) := by
  intro h
  exact witness_failed_phase40_lower.2 (h windowWitnessQ witness_local_selected_window)

end PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_bounds_nonempty
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_complete_selected_cuts
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_actual_ports
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_predecessor_slice
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_seven_earlier
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_sixteen_remaining
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_sixteen_phase44
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_original_sixteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_terminal_domains
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_local_selected_window
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.witness_failed_phase40_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenThirteenFiveWindow.local_selected_window_does_not_supply_phase40_lower
