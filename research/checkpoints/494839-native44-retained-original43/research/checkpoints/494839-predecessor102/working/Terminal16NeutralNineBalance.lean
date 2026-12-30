import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport

namespace W20ScalarT240.Terminal16NeutralNineBalance
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_neutral_nine_balance
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (P X R S T U V W B : Nat)
    (h16 : (rows.getD (b+16) []).take 10=[17,P,X,R,S,T,U,V,W,9])
    (h17 : (rows.getD (b+17) []).take 10=[10,7,6,4,6,6,8,9,13,B])
    (hzero : highCarry (b+16) (rows.getD (b+16) []) 10=0)
    (lowzero : lowCarry (b+16) (rows.getD (b+16) []) 10=0) :
    let C := (rows.getD (b+16) []).getD 10 0
    B=C+9 ∧ C≤9 ∧ lowCarry (b+16) (rows.getD (b+16) []) 11=0 ∧
      B+10*lowCarry (b+16) (rows.getD (b+16) []) 11≠C+10 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let C := (Q 16).getD 10 0
  let eta := highCarry (b+16) (Q 16) 11
  change (Q 16).take 10=[17,P,X,R,S,T,U,V,W,9] at h16
  change (Q 17).take 10=[10,7,6,4,6,6,8,9,13,B] at h17
  change highCarry (b+16) (Q 16) 10=0 at hzero
  change lowCarry (b+16) (Q 16) 10=0 at lowzero
  have hlen : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx : 10<(Q 16).length := by rw [hlen]; omega
  have p16eleven : (Q 16).take 11=[17,P,X,R,S,T,U,V,W,9,C] := by
    rw [take_succ_getD (Q 16) 10 idx,h16] <;> rfl
  have step := high_carry_step (b+16) (Q 16) 10 idx
  change highCarry (b+16) (Q 16) 10=(C+eta)/10 at step
  have quotient : (C+eta)/10=0 := step.symm.trans hzero
  have csmall : C≤9 := by omega
  have lowport : leftLow (b+16) (cut (b+16))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let L : Nat := (norm [17,P,X,R,S,T,U,V,W] 1).2
  have lower := lowzero
  unfold lowCarry at lower
  rw [h16,lowport] at lower
  change (9+L)/10=0 at lower
  have e16 := caps_window_partial_edge width rows hc b hb 16 (by decide) 11 (by decide) hw11
  change partialEdgeB 16 ((Q 16).take 11) ((Q 17).take 10) eta=true at e16
  rw [p16eleven,h17] at e16
  have output := congrArg (fun K : List Nat => K.getD 9 0)
    (moving_output 16 _ _ _ (by decide) e16)
  change (C+(9+L)/10)%10+(9+(C+eta)/10)%10=B at output
  rw [lower,quotient] at output
  change C%10+9=B at output
  have balance : B=C+9 := by omega
  have loweleven : lowCarry (b+16) (Q 16) 11=0 := by
    unfold lowCarry
    rw [p16eleven,lowport]
    change (C+(9+L)/10)/10=0
    rw [lower]
    omega
  refine ⟨balance,csmall,loweleven,?_⟩
  change B+10*lowCarry (b+16) (Q 16) 11≠C+10
  rw [loweleven,balance]
  omega

#print axioms caps_phase16_neutral_nine_balance
end W20ScalarT240.Terminal16NeutralNineBalance
