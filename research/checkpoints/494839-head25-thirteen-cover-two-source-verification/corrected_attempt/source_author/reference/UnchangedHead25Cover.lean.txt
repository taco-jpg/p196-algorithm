import P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24
import P196.W20ScalarT240.ActualPackedCarryGates
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal22Selected16Forced24Code0Head25
open JointChargeSupport ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The exact take13 projection of the retained4504 phase24 source literals.
No inward carry or physical transition is evaluated in forming this list. -/
def heads24 : List (List Nat) := [
  [14,3,18,1,4,7,12,15,7,17,3,11,7],
  [14,3,18,1,4,7,12,15,7,17,3,11,8],
  [14,3,18,1,4,7,12,15,7,17,3,11,10],
  [14,3,18,1,4,7,12,15,7,18,2,9,1],
  [14,3,18,1,4,7,12,15,7,18,2,9,2],
  [14,3,18,1,4,7,12,15,7,18,2,9,3],
  [14,3,18,1,4,7,12,15,7,18,2,9,4],
  [14,3,18,1,4,7,12,15,7,18,2,9,5],
  [14,3,18,1,4,7,12,15,7,18,2,9,6],
  [14,3,18,1,4,7,12,15,7,18,2,9,7],
  [14,3,18,1,4,7,12,15,7,18,2,9,8],
  [14,3,18,1,4,7,12,15,7,18,2,9,9],
  [14,3,18,1,4,7,12,15,7,18,2,9,10],
  [14,3,18,1,4,7,12,15,7,18,2,9,11],
  [14,3,18,1,4,7,12,15,7,18,2,9,12],
  [14,3,18,1,4,7,12,15,7,18,2,9,16],
  [14,3,18,1,4,7,12,15,7,18,2,18,0],
  [14,3,18,1,4,7,12,15,7,18,2,18,1],
  [14,3,18,1,4,7,12,15,7,18,2,18,2],
  [14,3,18,1,4,7,12,15,7,18,2,18,3],
  [14,3,18,1,4,7,12,15,7,18,2,18,4],
  [14,3,18,1,4,7,12,15,7,18,2,18,5],
  [14,3,18,1,4,7,12,15,7,18,2,18,6],
  [14,3,18,1,4,7,12,15,7,18,2,18,7],
  [14,3,18,1,4,7,12,15,7,18,2,18,8],
  [14,3,18,1,4,7,12,15,7,18,2,18,9],
  [14,3,18,1,4,7,12,15,7,18,2,18,10],
  [14,3,18,1,4,7,12,15,7,18,2,18,11],
  [14,3,18,1,4,7,12,15,7,18,2,18,12],
  [14,3,18,1,4,7,12,15,7,18,2,18,13],
  [14,3,18,1,4,7,12,15,7,18,2,18,14],
  [14,3,18,1,4,7,12,15,7,18,2,18,15],
  [14,3,18,1,4,7,12,15,7,18,2,18,16],
  [14,3,18,1,4,7,12,15,7,18,2,18,17]
]

/-- The thirteen phase25 heads in the same actual-row cover. -/
def heads25 : List (List Nat) := [
  [8,12,10,5,11,10,9,13,15,11,5,9],
  [8,12,10,5,11,10,9,13,15,11,5,10],
  [8,12,10,5,11,10,9,13,16,11,11,8],
  [8,12,10,5,11,10,9,13,16,11,11,9],
  [8,12,10,5,11,10,9,13,16,11,11,10],
  [8,12,10,5,11,10,9,13,16,11,11,11],
  [8,12,10,5,11,10,9,13,16,11,11,12],
  [8,12,10,5,11,10,9,13,16,11,11,13],
  [8,12,10,5,11,10,9,13,16,11,11,14],
  [8,12,10,5,11,10,9,13,16,11,11,15],
  [8,12,10,5,11,10,9,13,16,11,11,16],
  [8,12,10,5,11,10,9,13,16,11,11,17],
  [8,12,10,5,11,10,9,13,16,11,11,18]
]

theorem head_counts : heads24.length=34 ∧ heads25.length=13 := by
  decide +kernel

/-- A literal projection certificate only: it does not evaluate partialRaw. -/
theorem source_projection_check :
    Terminal22Selected16Fresh.forced24_0At.all
      (fun q => decide (q.take 13∈heads24))=true := by
  decide +kernel

theorem source_prefix_mem (q : List Nat)
    (hq : q∈Terminal22Selected16Fresh.forced24_0At) :
    q.take 13∈heads24 := by
  exact of_decide_eq_true (List.all_eq_true.mp source_projection_check q hq)

/-- The only new transition certificate has34 projected source literals
and BOTH Fin2 inlets. Its antecedent retains the same depth12 carry0. -/
theorem head_step24 :
    ∀ eta : Fin 2,
      heads24.all (fun q => decide
        (Terminal22Preimage171Earlier.gateOne 0 q eta.val=true →
          forwardPrefix 24 q eta.val 12∈heads25))=true := by
  decide +kernel

/-- The original full packed equation, with remaining code0 at phase24,
forces the actual depth12 carry to0 without selecting a new witness. -/
theorem packed_zero_carry24
    (rows : List (List Nat)) (b : Nat) (code : Fin 8)
    (hcode : code.val=
      highCarry (b+22) (rows.getD (b+22) []) 12+
        2*highCarry (b+23) (rows.getD (b+23) []) 12+
        4*highCarry (b+24) (rows.getD (b+24) []) 12)
    (hremaining : code.val/4=0) :
    highCarry (b+24) (rows.getD (b+24) []) 12=0 := by
  omega

/-- The source, gate, inward bit, output, and packed equation belong to
the SAME actual caps/rows/base. No future guard or provider certificate
is assumed, and no arbitrary member of the source union is declared reachable. -/
theorem caps_forced24_code0_head25_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (code : Fin 8)
    (hcode : code.val=
      highCarry (b+22) (rows.getD (b+22) []) 12+
        2*highCarry (b+23) (rows.getD (b+23) []) 12+
        4*highCarry (b+24) (rows.getD (b+24) []) 12)
    (hremaining : code.val/4=0)
    (hsrc : (rows.getD (b+24) []).take 15∈
      Terminal22Selected16Fresh.forced24_0At) :
    (rows.getD (b+25) []).take 12∈heads25 := by
  have hcarry := packed_zero_carry24 rows b code hcode hremaining
  have hgate := Terminal22Preimage171Earlier.caps_gate_one
    width rows hc b hb 24 (by decide) hw15 0 hcarry
  have hsmall : (rows.getD (b+24) []).take 13∈heads24 := by
    have h := source_prefix_mem ((rows.getD (b+24) []).take 15) hsrc
    simpa only [List.take_take, Nat.min_eq_left (by decide : 13≤15)] using h
  obtain ⟨eta, heta, hout⟩ := caps_forward_prefix
    width rows hc b hb 24 (by decide) 13 (by decide) (by omega)
      12 (by decide)
  have hsame : eta.val=highCarry (b+24) (rows.getD (b+24) []) 13 := by
    simpa only [highCarry] using heta
  have hgateEta :
      Terminal22Preimage171Earlier.gateOne 0
        ((rows.getD (b+24) []).take 13) eta.val=true := by
    simpa only [hsame] using hgate
  have hstep :
      Terminal22Preimage171Earlier.gateOne 0
        ((rows.getD (b+24) []).take 13) eta.val=true →
        forwardPrefix 24 ((rows.getD (b+24) []).take 13) eta.val 12∈heads25 :=
    of_decide_eq_true (List.all_eq_true.mp (head_step24 eta) _ hsmall)
  simpa only [hout] using hstep hgateEta

#print axioms head_counts
#print axioms source_projection_check
#print axioms source_prefix_mem
#print axioms head_step24
#print axioms packed_zero_carry24
#print axioms caps_forced24_code0_head25_cover
end W20ScalarT240.Terminal22Selected16Forced24Code0Head25
