import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal20LowTwelveSupport
namespace W20ScalarT240.Terminal17LowTwelveBackward
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal20LowTwelveSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem caps_phase17_low_twelve_backward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (Z E : Nat) (hE : E=5 ∨ E=14 ∨ E=9)
    (h17 : (rows.getD (b+17) []).take 9=[10,7,6,4,6,6,8,Z,13])
    (h18 : (rows.getD (b+18) []).take 10=[1,15,12,8,12,12,17,9,7,E])
    (sides : (Z=9 ∧ highCarry (b+17) (rows.getD (b+17) []) 9=1) ∨
      (Z=14 ∧ highCarry (b+17) (rows.getD (b+17) []) 9=0)) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Z=9 ∧ ((E=5 ∧ a 17 9=12 ∧ c 17 10=0) ∨
      (E=14 ∧ a 17 9=16 ∧ c 17 10=1) ∨
      (E=9 ∧ a 17 9=14 ∧ c 17 10=0))) ∨
    (Z=14 ∧ ((E=5 ∧ a 17 9=2 ∧ c 17 10=0) ∨
      (E=14 ∧ a 17 9=6 ∧ c 17 10=1) ∨
      (E=9 ∧ (a 17 9=4 ∨ a 17 9=9) ∧ c 17 10=0))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 17).take 9=[10,7,6,4,6,6,8,Z,13] at h17
  change (Q 18).take 10=[1,15,12,8,12,12,17,9,7,E] at h18
  change (Z=9 ∧ c 17 9=1) ∨ (Z=14 ∧ c 17 9=0) at sides
  have hlen : (Q 17).length=width :=
    (caps_head_data width rows hc (b+17)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have idx : 9<(Q 17).length := by rw [hlen]; omega
  have p17ten : (Q 17).take 10=[10,7,6,4,6,6,8,Z,13,a 17 9] := by
    rw [take_succ_getD (Q 17) 9 idx,h17] <;> rfl
  have e17 := caps_window_partial_edge width rows hc b hb 17 (by decide) 10 (by decide) hw10
  change partialEdgeB 17 ((Q 17).take 10) ((Q 18).take 10) (c 17 10)=true at e17
  rw [p17ten,h18] at e17
  have g17 := partial_bounds _ _ _ _ e17
  have eq17 := congrArg (fun K : List Nat => K.getD 9 0)
    (stationary_output 17 _ _ _ (by decide) e17)
  have step17 := high_carry_step (b+17) (Q 17) 9 idx
  change c 17 9=(a 17 9+c 17 10)/10 at step17
  rcases sides with ⟨rfl,h179⟩ | ⟨rfl,h179⟩
  · change (a 17 9+1)%10+(a 17 9+c 17 10)%10=E at eq17
    have quotient : (a 17 9+c 17 10)/10=1 := step17.symm.trans h179
    have found := phase17_high_five_fourteen_nine_sources
      ⟨a 17 9,Nat.lt_succ_of_le (g17.1 (a 17 9) (by simp))⟩
      ⟨c 17 10,Nat.lt_succ_of_le g17.2⟩
      ⟨E,by rcases hE with rfl | rfl | rfl <;> decide⟩ hE quotient eq17
    exact Or.inl ⟨rfl,found⟩
  · change (a 17 9+1)%10+(a 17 9+c 17 10)%10=E at eq17
    have quotient : (a 17 9+c 17 10)/10=0 := step17.symm.trans h179
    have found := phase17_low_five_fourteen_nine_sources
      ⟨a 17 9,Nat.lt_succ_of_le (g17.1 (a 17 9) (by simp))⟩
      ⟨c 17 10,Nat.lt_succ_of_le g17.2⟩
      ⟨E,by rcases hE with rfl | rfl | rfl <;> decide⟩ hE quotient eq17
    exact Or.inr ⟨rfl,found⟩

#print axioms caps_phase17_low_twelve_backward
end W20ScalarT240.Terminal17LowTwelveBackward
