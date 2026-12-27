import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion

/-! A closed diagnostic for the fixed selected39--53 local word.
The same selected Q39 has the required aligned Q40 and complete phase40
terminal10 image, but fails the accepted phase39 forward outlet.
This rejects only this concrete earlier extension. It is not an exclusion
of the t16 branch or a claim about a whole returning witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyEightFortyPrefix PhaseFortyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyNineSelectedWindowRejection

def selectedQ39 : List Nat := [11,6,11,13,10,18,4,2,12,12,6]
def selectedQ40 : List Nat := [2,14,3,8,2,17,9,5,5,5,14]
def selectedQ41 : List Nat := [10,7,8,11,10,10,7,15,10,10,10]

theorem selected_q39_forward_zero : exitCarry selectedQ39 0=0 := by
  decide

theorem selected_q39_reverse_one : exitCarry selectedQ39.reverse 1=1 := by
  decide

theorem selected_q39_last_six : selectedQ39.getLastD 0=6 := by
  decide

theorem selected_q39_aligned :
    N152CarrySeparation.NeutralRunInverse.aligned selectedQ39 0 1=
      selectedQ40 := by
  decide

theorem selected_phase40_terminal :
    phase40Prefix selectedQ40=selectedQ41++[10] := by
  decide

/-- Every retained phase38/39 terminal row uses a final coefficient12 or16.
The actual selected final coefficient6 satisfies none of these rows. -/
theorem selected_q39_no_terminal_state (t p b : Nat)
    (h : PhaseThirtyEightFortyTerminalState t p (selectedQ39.getLastD 0) b) :
    False := by
  rcases h with ⟨_,_,ha,_⟩|⟨_,_,ha,_⟩|⟨_,_,ha,_⟩|⟨_,_,ha,_⟩
  · exact (by decide : (6 : Nat)≠12) (selected_q39_last_six.symm.trans ha)
  · exact (by decide : (6 : Nat)≠12) (selected_q39_last_six.symm.trans ha)
  · exact (by decide : (6 : Nat)≠16) (selected_q39_last_six.symm.trans ha)
  · exact (by decide : (6 : Nat)≠16) (selected_q39_last_six.symm.trans ha)

/-- The accepted phase39 theorem retains both terminal words. Its forward
outlet already contradicts the fixed selected source, independently of Z. -/
theorem selected_q39_no_phase39_accept (Z : List Nat)
    (h : Accept (leftFrame (tableFrame 39) 1 7 14)
      (selectedQ39++[16,16]) (Z++[14,14])) : False := by
  have hp := phase39_sixteen_prefix selectedQ39 Z h
  have hbad : (0 : Nat)=1 := selected_q39_forward_zero.symm.trans hp.2.1
  exact (by decide : (0 : Nat)≠1) hbad

/-- The full earlier parent is consumed without replacing its T/R/L words.
Its literal Q39=L field transports the mandatory forward outlet. -/
theorem selected_q39_no_earlier_parent (Q : Nat → List Nat)
    (hword : Q 39=selectedQ39)
    (htrace : PhaseThirtySevenFortyTerminalTrace Q) : False := by
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,
    h39,hLf,hrest⟩ := htrace
  have hLselected : L=selectedQ39 := h39.symm.trans hword
  have hf : exitCarry selectedQ39 0=1 := by
    simpa only [hLselected] using hLf
  have hbad : (0 : Nat)=1 := selected_q39_forward_zero.symm.trans hf
  exact (by decide : (0 : Nat)≠1) hbad

/-- The accepted complete producer rules out this one concrete Q39 only.
No local witness is promoted to ReturningLeftCap or First228. -/
theorem returning_q39_ne_selected (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) : Q 39≠selectedQ39 := by
  intro hword
  exact selected_q39_no_earlier_parent Q hword
    (returning_phase37_forty_terminal_trace Q h).2

#print axioms selected_q39_forward_zero
#print axioms selected_q39_reverse_one
#print axioms selected_q39_last_six
#print axioms selected_q39_aligned
#print axioms selected_phase40_terminal
#print axioms selected_q39_no_terminal_state
#print axioms selected_q39_no_phase39_accept
#print axioms selected_q39_no_earlier_parent
#print axioms returning_q39_ne_selected
end PhaseThirtyNineSelectedWindowRejection
end UniformCapLeftTailDynamics
