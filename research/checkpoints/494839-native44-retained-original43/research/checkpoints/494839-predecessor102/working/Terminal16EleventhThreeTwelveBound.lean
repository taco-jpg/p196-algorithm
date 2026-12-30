import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal18HighNinthShiftSupport

namespace W20ScalarT240.Terminal16EleventhThreeTwelveBound
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal18HighNinthShiftSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem moving_three_twelve_upper : ∀ C D : Fin 19, ∀ H L : Fin 2,
    (C.val=3 ∨ C.val=12) →
    (D.val+(C.val+L.val)/10)%10+(C.val+(D.val+H.val)/10)%10≤13 := by
  decide +kernel

theorem caps_phase16_eleventh_three_twelve_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)
    (P X R S T U V W A C Z : Nat) (hC : C=3 ∨ C=12)
    (h16 : (rows.getD (b+16) []).take 11=[17,P,X,R,S,T,U,V,W,A,C])
    (h17 : (rows.getD (b+17) []).take 11=[10,7,6,4,6,6,8,9,13,12,Z]) :
    Z≤13 ∧ (Z=13 → highCarry (b+17) (rows.getD (b+17) []) 11=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let D := (Q 16).getD 11 0
  let eta := highCarry (b+16) (Q 16) 12
  change (Q 16).take 11=[17,P,X,R,S,T,U,V,W,A,C] at h16
  change (Q 17).take 11=[10,7,6,4,6,6,8,9,13,12,Z] at h17
  have hlen : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx : 11<(Q 16).length := by rw [hlen]; omega
  have p16twelve : (Q 16).take 12=[17,P,X,R,S,T,U,V,W,A,C,D] := by
    rw [take_succ_getD (Q 16) 11 idx,h16] <;> rfl
  have edge := caps_window_partial_edge width rows hc b hb 16 (by decide) 12 (by decide) hw12
  change partialEdgeB 16 ((Q 16).take 12) ((Q 17).take 11) eta=true at edge
  rw [p16twelve,h17] at edge
  have bounds := partial_bounds _ _ _ _ edge
  have output := congrArg (fun K : List Nat => K.getD 10 0)
    (moving_output 16 _ _ _ (by decide) edge)
  let L : Nat := (norm [17,P,X,R,S,T,U,V,W,A] 1).2
  change (D+(C+L)/10)%10+(C+(D+eta)/10)%10=Z at output
  have prefix_bound : ∀ x∈([17,P,X,R,S,T,U,V,W,A] : List Nat),x≤18 := by
    intro x hx
    exact bounds.1 x (List.mem_of_mem_take
      (show x∈([17,P,X,R,S,T,U,V,W,A,C,D] : List Nat).take 10 from hx))
  have hL : L≤1 :=
    norm_carry_le_one [17,P,X,R,S,T,U,V,W,A] 1 prefix_bound (by decide)
  have upper : Z≤13 := by
    rw [← output]
    exact moving_three_twelve_upper
      ⟨C,Nat.lt_succ_of_le (bounds.1 C (by simp))⟩
      ⟨D,Nat.lt_succ_of_le (bounds.1 D (by simp))⟩
      ⟨eta,Nat.lt_succ_of_le bounds.2⟩ ⟨L,Nat.lt_succ_of_le hL⟩ hC
  refine ⟨upper,?_⟩
  intro equal
  have witness := moving_three_twelve_to_thirteen
    ⟨C,Nat.lt_succ_of_le (bounds.1 C (by simp))⟩
    ⟨D,Nat.lt_succ_of_le (bounds.1 D (by simp))⟩
    ⟨eta,Nat.lt_succ_of_le bounds.2⟩ ⟨L,Nat.lt_succ_of_le hL⟩ hC (output.trans equal)
  change C=3 ∧ D=9 ∧ eta=1 ∧ (C+L)/10=0 ∧ (D+eta)/10=1 at witness
  have lowport : leftLow (b+16) (cut (b+16))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have low12 : lowCarry (b+16) (Q 16) 12=0 := by
    unfold lowCarry
    rw [p16twelve,lowport]
    change (D+(C+L)/10)/10=0
    rw [witness.2.1,witness.2.2.2.1]
  have edge16 : edgeB width (b+16) (Q 16) (Q 17)=true := by
    have he := caps_edge width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    have next : (b+16+1)%240=b+17 := by
      rcases hb with rfl | rfl | rfl <;> decide
    simpa only [next] using he
  have edge17 := caps_window_partial_edge width rows hc b hb 17 (by decide)
    11 (by decide) (Nat.le_trans (by decide : 11≤12) hw12)
  have target_bound := (partial_bounds _ _ _ _ edge17).2
  change highCarry (b+17) (Q 17) 11≤1 at target_bound
  change highCarry (b+17) (Q 17) 11=0
  apply Classical.byContradiction
  intro nonzero
  have target_one : highCarry (b+17) (Q 17) 11=1 := by omega
  exact MovingNineTail.moving_nine_tail_dual_impossible
    width (b+16) (b+17) (Q 16) (Q 17) 12 edge16
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by decide) hw12 witness.2.1 low12 witness.2.2.1 target_one

#print axioms moving_three_twelve_upper
#print axioms caps_phase16_eleventh_three_twelve_upper
end W20ScalarT240.Terminal16EleventhThreeTwelveBound
