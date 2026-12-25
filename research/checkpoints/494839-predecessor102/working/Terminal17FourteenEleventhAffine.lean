import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport

namespace W20ScalarT240.Terminal17FourteenEleventhAffine
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase17_fourteen_eleventh_affine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (Z B E Y : Nat) (hY : 0<Y) (hne : Y≠9)
    (h17 : (rows.getD (b+17) []).take 10=[10,7,6,4,6,6,8,Z,13,B])
    (h18 : (rows.getD (b+18) []).take 11=[1,15,12,8,12,12,17,9,7,E,Y])
    (branches :
      (Z=9 ∧ B=12 ∧ highCarry (b+17) (rows.getD (b+17) []) 10=1) ∨
      (Z=9 ∧ B=17 ∧ highCarry (b+17) (rows.getD (b+17) []) 10=0) ∨
      (Z=14 ∧ B=7 ∧ highCarry (b+17) (rows.getD (b+17) []) 10=0)) :
    let A := (rows.getD (b+17) []).getD 10 0
    let eta := highCarry (b+17) (rows.getD (b+17) []) 11
    eta≤1 ∧
      ((Z=9 ∧ B=12 ∧ 10≤A ∧ Y+19=2*A+eta) ∨
       (Z=9 ∧ B=17 ∧ A≤8 ∧ Y=2*A+1+eta) ∨
       (Z=14 ∧ B=7 ∧ A≤9 ∧ Y=2*A+eta)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let A := (Q 17).getD 10 0
  let eta := highCarry (b+17) (Q 17) 11
  let H := highCarry (b+17) (Q 17) 10
  change (Q 17).take 10=[10,7,6,4,6,6,8,Z,13,B] at h17
  change (Q 18).take 11=[1,15,12,8,12,12,17,9,7,E,Y] at h18
  change (Z=9 ∧ B=12 ∧ H=1) ∨ (Z=9 ∧ B=17 ∧ H=0) ∨
    (Z=14 ∧ B=7 ∧ H=0) at branches
  have hlen : (Q 17).length=width :=
    (caps_head_data width rows hc (b+17)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx : 10<(Q 17).length := by rw [hlen]; omega
  have p17eleven : (Q 17).take 11=[10,7,6,4,6,6,8,Z,13,B,A] := by
    rw [take_succ_getD (Q 17) 10 idx,h17] <;> rfl
  have edge := caps_window_partial_edge width rows hc b hb 17 (by decide) 11 (by decide) hw11
  change partialEdgeB 17 ((Q 17).take 11) ((Q 18).take 11) eta=true at edge
  rw [p17eleven,h18] at edge
  have bounds := partial_bounds _ _ _ _ edge
  have hA : A≤18 := bounds.1 A (by simp)
  have heta : eta≤1 := bounds.2
  have eq17 := congrArg (fun K : List Nat => K.getD 10 0)
    (stationary_output 17 _ _ _ (by decide) edge)
  have step := high_carry_step (b+17) (Q 17) 10 idx
  change H=(A+eta)/10 at step
  change eta≤1 ∧
      ((Z=9 ∧ B=12 ∧ 10≤A ∧ Y+19=2*A+eta) ∨
       (Z=9 ∧ B=17 ∧ A≤8 ∧ Y=2*A+1+eta) ∨
       (Z=14 ∧ B=7 ∧ A≤9 ∧ Y=2*A+eta))
  refine ⟨heta,?_⟩
  rcases branches with ⟨rfl,rfl,high⟩ | ⟨rfl,rfl,high⟩ | ⟨rfl,rfl,high⟩
  · change (A+1)%10+(A+eta)%10=Y at eq17
    have quotient : (A+eta)/10=1 := step.symm.trans high
    refine Or.inl ⟨rfl,rfl,?_,?_⟩ <;> omega
  · change (A+1)%10+(A+eta)%10=Y at eq17
    have quotient : (A+eta)/10=0 := step.symm.trans high
    refine Or.inr (Or.inl ⟨rfl,rfl,?_,?_⟩) <;> omega
  · change A%10+(A+eta)%10=Y at eq17
    have quotient : (A+eta)/10=0 := step.symm.trans high
    refine Or.inr (Or.inr ⟨rfl,rfl,?_,?_⟩) <;> omega

#print axioms caps_phase17_fourteen_eleventh_affine
end W20ScalarT240.Terminal17FourteenEleventhAffine
