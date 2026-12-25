import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport

namespace W20ScalarT240.Terminal17LowFirstEight
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase17_low_first_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (h17 : (rows.getD (b+17) []).take 6=[10,7,6,4,6,6])
    (h176 : highCarry (b+17) (rows.getD (b+17) []) 6=0)
    (h18 : (rows.getD (b+18) []).take 8=[1,15,12,8,12,12,17,9]) :
    ((rows.getD (b+17) []).take 8=[10,7,6,4,6,6,8,9] ∨
      (rows.getD (b+17) []).take 8=[10,7,6,4,6,6,8,14]) ∧
    highCarry (b+17) (rows.getD (b+17) []) 7=1 ∧
    highCarry (b+17) (rows.getD (b+17) []) 8=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 17).take 6=[10,7,6,4,6,6] at h17
  change c 17 6=0 at h176
  change (Q 18).take 8=[1,15,12,8,12,12,17,9] at h18
  have hlen17 : (Q 17).length=width :=
    (caps_head_data width rows hc (b+17)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have hindex (k : Nat) (hk : k<8) : k<(Q 17).length := by
    rw [hlen17]
    exact Nat.lt_of_lt_of_le hk hw8
  have p17_7 : (Q 17).take 7=[10,7,6,4,6,6,a 17 6] := by
    rw [take_succ_getD (Q 17) 6 (hindex 6 (by decide)),h17] <;> rfl
  have p18_7 : (Q 18).take 7=[1,15,12,8,12,12,17] := by
    simpa [List.take_take] using congrArg (fun T : List Nat => T.take 7) h18
  have e17_7 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤8) hw8)
  change partialEdgeB 17 ((Q 17).take 7) ((Q 18).take 7) (c 17 7)=true at e17_7
  rw [p17_7,p18_7] at e17_7
  have g17_7 := partial_bounds _ _ _ _ e17_7
  have out17_7 := stationary_output 17 _ _ _ (by decide) e17_7
  have eq17_7 := congrArg (fun T : List Nat => T.getD 6 0) out17_7
  change (a 17 6+0)%10+(a 17 6+c 17 7)%10=17 at eq17_7
  have step17_6 := high_carry_step (b+17) (Q 17) 6 (hindex 6 (by decide))
  change c 17 6=(a 17 6+c 17 7)/10 at step17_6
  have cases7 := phase17_low_third_pairs (a 17 6) (c 17 7) 17
    (g17_7.1 (a 17 6) (by simp)) g17_7.2
    (Or.inr (Or.inr (Or.inr rfl))) (step17_6.symm.trans h176) eq17_7
  have seventh : a 17 6=8 ∧ c 17 7=1 := by
    rcases cases7 with h3 | h12 | h8 | h17
    · exact False.elim ((by decide : ¬(17 : Nat)=3) h3.1)
    · exact False.elim ((by decide : ¬(17 : Nat)=12) h12.1)
    · exact False.elim ((by decide : ¬(17 : Nat)=8) h8.1)
    · exact h17.2
  have p17_7_fixed : (Q 17).take 7=[10,7,6,4,6,6,8] := by
    simpa only [seventh.1] using p17_7
  have p17_8 : (Q 17).take 8=[10,7,6,4,6,6,8,a 17 7] := by
    rw [take_succ_getD (Q 17) 7 (hindex 7 (by decide)),p17_7_fixed] <;> rfl
  have e17_8 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 8 (by decide) hw8
  change partialEdgeB 17 ((Q 17).take 8) ((Q 18).take 8) (c 17 8)=true at e17_8
  rw [p17_8,h18] at e17_8
  have g17_8 := partial_bounds _ _ _ _ e17_8
  have out17_8 := stationary_output 17 _ _ _ (by decide) e17_8
  have eq17_8 := congrArg (fun T : List Nat => T.getD 7 0) out17_8
  change (a 17 7+0)%10+(a 17 7+c 17 8)%10=9 at eq17_8
  have step17_7 := high_carry_step (b+17) (Q 17) 7 (hindex 7 (by decide))
  change c 17 7=(a 17 7+c 17 8)/10 at step17_7
  have eighth := phase19_third_nine (a 17 7) (c 17 8)
    (g17_8.1 (a 17 7) (by simp)) g17_8.2
    (step17_7.symm.trans seventh.2) eq17_8
  refine ⟨?_,seventh.2,eighth.2⟩
  rcases eighth.1 with nine | fourteen
  · exact Or.inl (by simpa only [nine] using p17_8)
  · exact Or.inr (by simpa only [fourteen] using p17_8)

#print axioms caps_phase17_low_first_eight
end W20ScalarT240.Terminal17LowFirstEight
