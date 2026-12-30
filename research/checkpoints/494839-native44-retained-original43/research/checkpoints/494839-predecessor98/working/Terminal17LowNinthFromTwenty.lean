import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal18HighNinthSupport
import P196.W20ScalarT240.Terminal18HighNinthShiftSupport
import P196.W20ScalarT240.Terminal16LowNinthSupport

namespace W20ScalarT240.Terminal17LowNinthFromTwenty
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal18HighNinthSupport Terminal18HighNinthShiftSupport Terminal16LowNinthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase17_low_ninth_from_twenty
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw9 : 9≤width)
    (Z : Nat) (hZ : Z=9 ∨ Z=14)
    (h17 : (rows.getD (b+17) []).take 8=[10,7,6,4,6,6,8,Z])
    (h178 : highCarry (b+17) (rows.getD (b+17) []) 8=1)
    (h18 : (rows.getD (b+18) []).take 8=[1,15,12,8,12,12,17,9])
    (h188 : highCarry (b+18) (rows.getD (b+18) []) 8=0)
    (h19 : (rows.getD (b+19) []).take 8=[6,7,9,11,11,6,11,7])
    (h198 : highCarry (b+19) (rows.getD (b+19) []) 8=1)
    (h20 : (rows.getD (b+20) []).take 9=[12,15,9,3,3,14,2,16,15]) :
    (rows.getD (b+17) []).take 9=[10,7,6,4,6,6,8,Z,13] ∧
    (rows.getD (b+18) []).take 9=[1,15,12,8,12,12,17,9,7] ∧
    (rows.getD (b+19) []).take 9=[6,7,9,11,11,6,11,7,17] ∧
    ((Z=9 ∧ highCarry (b+17) (rows.getD (b+17) []) 9=1) ∨
     (Z=14 ∧ highCarry (b+17) (rows.getD (b+17) []) 9=0)) ∧
    highCarry (b+19) (rows.getD (b+19) []) 9=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 17).take 8=[10,7,6,4,6,6,8,Z] at h17
  change (Q 18).take 8=[1,15,12,8,12,12,17,9] at h18
  change (Q 19).take 8=[6,7,9,11,11,6,11,7] at h19
  change (Q 20).take 9=[12,15,9,3,3,14,2,16,15] at h20
  change c 17 8=1 at h178
  change c 18 8=0 at h188
  change c 19 8=1 at h198
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have hindex (s : Nat) (hs : s≤20) : 8<(Q s).length := by
    rw [hlen s hs]
    exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9
  have p19_9 : (Q 19).take 9=[6,7,9,11,11,6,11,7,a 19 8] := by
    rw [take_succ_getD (Q 19) 8 (hindex 19 (by decide)),h19] <;> rfl
  have e19_9 := caps_window_partial_edge width rows hc b hb
    19 (by decide) 9 (by decide) hw9
  change partialEdgeB 19 ((Q 19).take 9) ((Q 20).take 9) (c 19 9)=true at e19_9
  rw [p19_9,h20] at e19_9
  have g19_9 := partial_bounds _ _ _ _ e19_9
  have out19_9 := stationary_output 19 _ _ _ (by decide) e19_9
  have eq19_9 := congrArg (fun T : List Nat => T.getD 8 0) out19_9
  change (a 19 8+0)%10+(a 19 8+c 19 9)%10=15 at eq19_9
  have step19_8 := high_carry_step (b+19) (Q 19) 8 (hindex 19 (by decide))
  change c 19 8=(a 19 8+c 19 9)/10 at step19_8
  have ninth19 := low_zero_high_one_to_fifteen
    ⟨a 19 8,Nat.lt_succ_of_le (g19_9.1 (a 19 8) (by simp))⟩
    ⟨c 19 9,Nat.lt_succ_of_le g19_9.2⟩ (step19_8.symm.trans h198) eq19_9
  change a 19 8=17 ∧ c 19 9=1 at ninth19
  have p19_9_fixed : (Q 19).take 9=[6,7,9,11,11,6,11,7,17] := by
    simpa only [ninth19.1] using p19_9
  have p18_9 : (Q 18).take 9=[1,15,12,8,12,12,17,9,a 18 8] := by
    rw [take_succ_getD (Q 18) 8 (hindex 18 (by decide)),h18] <;> rfl
  have e18_9 := caps_window_partial_edge width rows hc b hb
    18 (by decide) 9 (by decide) hw9
  change partialEdgeB 18 ((Q 18).take 9) ((Q 19).take 9) (c 18 9)=true at e18_9
  rw [p18_9,p19_9_fixed] at e18_9
  have g18_9 := partial_bounds _ _ _ _ e18_9
  have out18_9 := stationary_output 18 _ _ _ (by decide) e18_9
  have eq18_9 := congrArg (fun T : List Nat => T.getD 8 0) out18_9
  change (a 18 8+1)%10+(9+(a 18 8+c 18 9)/10)%10=17 at eq18_9
  have step18_8 := high_carry_step (b+18) (Q 18) 8 (hindex 18 (by decide))
  change c 18 8=(a 18 8+c 18 9)/10 at step18_8
  have ninth18 := phase18_previous_nine_to_seventeen
    ⟨a 18 8,Nat.lt_succ_of_le (g18_9.1 (a 18 8) (by simp))⟩
    ⟨c 18 9,Nat.lt_succ_of_le g18_9.2⟩ (step18_8.symm.trans h188) eq18_9
  change a 18 8=7 at ninth18
  have p18_9_fixed : (Q 18).take 9=[1,15,12,8,12,12,17,9,7] := by
    simpa only [ninth18] using p18_9
  have p17_9 : (Q 17).take 9=[10,7,6,4,6,6,8,Z,a 17 8] := by
    rw [take_succ_getD (Q 17) 8 (hindex 17 (by decide)),h17] <;> rfl
  have e17_9 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 9 (by decide) hw9
  change partialEdgeB 17 ((Q 17).take 9) ((Q 18).take 9) (c 17 9)=true at e17_9
  rw [p17_9,p18_9_fixed] at e17_9
  have g17_9 := partial_bounds _ _ _ _ e17_9
  have out17_9 := stationary_output 17 _ _ _ (by decide) e17_9
  have eq17_9 := congrArg (fun T : List Nat => T.getD 8 0) out17_9
  change (a 17 8+Z/10)%10+(a 17 8+c 17 9)%10=7 at eq17_9
  have step17_8 := high_carry_step (b+17) (Q 17) 8 (hindex 17 (by decide))
  change c 17 8=(a 17 8+c 17 9)/10 at step17_8
  have ninth17 : a 17 8=13 ∧ ((Z=9 ∧ c 17 9=1) ∨ (Z=14 ∧ c 17 9=0)) := by
    rcases hZ with nine | fourteen
    · rw [nine] at eq17_9
      have found := phase17_high_to_seven
        ⟨a 17 8,Nat.lt_succ_of_le (g17_9.1 (a 17 8) (by simp))⟩
        ⟨c 17 9,Nat.lt_succ_of_le g17_9.2⟩ (step17_8.symm.trans h178) eq17_9
      exact ⟨found.1,Or.inl ⟨nine,found.2⟩⟩
    · rw [fourteen] at eq17_9
      have found := phase17_low_one_to_seven
        ⟨a 17 8,Nat.lt_succ_of_le (g17_9.1 (a 17 8) (by simp))⟩
        ⟨c 17 9,Nat.lt_succ_of_le g17_9.2⟩ (step17_8.symm.trans h178) eq17_9
      exact ⟨found.1,Or.inr ⟨fourteen,found.2⟩⟩
  refine ⟨?_,p18_9_fixed,p19_9_fixed,ninth17.2,ninth19.2⟩
  simpa only [ninth17.1] using p17_9

#print axioms caps_phase17_low_ninth_from_twenty
end W20ScalarT240.Terminal17LowNinthFromTwenty
