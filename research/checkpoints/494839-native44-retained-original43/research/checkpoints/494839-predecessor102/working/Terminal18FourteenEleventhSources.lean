import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport

namespace W20ScalarT240.Terminal18FourteenEleventhSources
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem after_six_fifteen_to_nine_ten_fourteen :
    ∀ E Y : Fin 19, ∀ H : Fin 2, (E.val=6 ∨ E.val=15) →
    (((Y.val+E.val/10)%10+(E.val+(Y.val+H.val)/10)%10=9 →
       ((Y.val=3 ∧ (Y.val+H.val)/10=0) ∨ (Y.val=12 ∧ (Y.val+H.val)/10=1))) ∧
     ((Y.val+E.val/10)%10+(E.val+(Y.val+H.val)/10)%10=10 →
       ((Y.val=4 ∧ (Y.val+H.val)/10=0) ∨ (Y.val=13 ∧ (Y.val+H.val)/10=1))) ∧
     ((Y.val+E.val/10)%10+(E.val+(Y.val+H.val)/10)%10=14 →
       ((Y.val=8 ∧ (Y.val+H.val)/10=0) ∨ (Y.val=17 ∧ (Y.val+H.val)/10=1)))) := by
  decide +kernel

theorem caps_phase18_fourteen_eleventh_sources
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (E X : Nat) (hE : E=6 ∨ E=15) (hX : X=9 ∨ X=10 ∨ X=14)
    (h18 : (rows.getD (b+18) []).take 10=[1,15,12,8,12,12,17,9,7,E])
    (h19 : (rows.getD (b+19) []).take 11=[6,7,9,11,11,6,11,7,17,13,X]) :
    let Y := (rows.getD (b+18) []).getD 10 0
    let H := highCarry (b+18) (rows.getD (b+18) []) 10
    (X=9 ∧ ((Y=3 ∧ H=0) ∨ (Y=12 ∧ H=1))) ∨
    (X=10 ∧ ((Y=4 ∧ H=0) ∨ (Y=13 ∧ H=1))) ∨
    (X=14 ∧ ((Y=8 ∧ H=0) ∨ (Y=17 ∧ H=1))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let Y := (Q 18).getD 10 0
  let eta := highCarry (b+18) (Q 18) 11
  let H := highCarry (b+18) (Q 18) 10
  change (Q 18).take 10=[1,15,12,8,12,12,17,9,7,E] at h18
  change (Q 19).take 11=[6,7,9,11,11,6,11,7,17,13,X] at h19
  have hlen : (Q 18).length=width :=
    (caps_head_data width rows hc (b+18)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx : 10<(Q 18).length := by rw [hlen]; omega
  have p18eleven : (Q 18).take 11=[1,15,12,8,12,12,17,9,7,E,Y] := by
    rw [take_succ_getD (Q 18) 10 idx,h18] <;> rfl
  have edge := caps_window_partial_edge width rows hc b hb 18 (by decide) 11 (by decide) hw11
  change partialEdgeB 18 ((Q 18).take 11) ((Q 19).take 11) eta=true at edge
  rw [p18eleven,h19] at edge
  have bounds := partial_bounds _ _ _ _ edge
  have eq18 := congrArg (fun K : List Nat => K.getD 10 0)
    (stationary_output 18 _ _ _ (by decide) edge)
  change (Y+E/10)%10+(E+(Y+eta)/10)%10=X at eq18
  have step := high_carry_step (b+18) (Q 18) 10 idx
  change H=(Y+eta)/10 at step
  have found := after_six_fifteen_to_nine_ten_fourteen
    ⟨E,Nat.lt_succ_of_le (bounds.1 E (by simp))⟩
    ⟨Y,Nat.lt_succ_of_le (bounds.1 Y (by simp))⟩
    ⟨eta,Nat.lt_succ_of_le bounds.2⟩ hE
  have transport (small large : Nat)
      (pairs : (Y=small ∧ (Y+eta)/10=0) ∨ (Y=large ∧ (Y+eta)/10=1)) :
      (Y=small ∧ H=0) ∨ (Y=large ∧ H=1) :=
    pairs.elim (fun h => Or.inl ⟨h.1,step.trans h.2⟩)
      (fun h => Or.inr ⟨h.1,step.trans h.2⟩)
  rcases hX with nine | ten | fourteen
  · exact Or.inl ⟨nine,transport 3 12 (found.1 (eq18.trans nine))⟩
  · exact Or.inr (Or.inl ⟨ten,transport 4 13 (found.2.1 (eq18.trans ten))⟩)
  · exact Or.inr (Or.inr ⟨fourteen,transport 8 17 (found.2.2 (eq18.trans fourteen))⟩)

#print axioms after_six_fifteen_to_nine_ten_fourteen
#print axioms caps_phase18_fourteen_eleventh_sources
end W20ScalarT240.Terminal18FourteenEleventhSources
