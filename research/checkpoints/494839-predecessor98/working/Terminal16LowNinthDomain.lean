import P196.W20ScalarT240.Terminal16LowFirstSix
import P196.W20ScalarT240.Terminal16LowNinthSupport

namespace W20ScalarT240.Terminal16LowNinthDomain
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open Terminal20ThreeFiveFourteenLowCoreSupport Terminal16LowNinthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_low_ninth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw9 : 9≤width)
    (P X R S T U Z : Nat)
    (hP : P=2 ∨ P=11) (hX : X=5 ∨ X=14)
    (hR : R=1 ∨ R=10) (hS : S=3 ∨ S=12)
    (hT : T=3 ∨ T=12) (hU : U=3 ∨ U=12) (hZ : Z=9 ∨ Z=14)
    (h16 : (rows.getD (b+16) []).take 7=[17,P,X,R,S,T,U])
    (h17 : (rows.getD (b+17) []).take 8=[10,7,6,4,6,6,8,Z]) :
    let V := (rows.getD (b+16) []).getD 7 0
    let W := (rows.getD (b+16) []).getD 8 0
    (V=5 ∨ V=14) ∧
      ((Z=9 ∧ (W=4 ∨ W=13)) ∨
       (Z=14 ∧ ((W=9 ∧ highCarry (b+16) (rows.getD (b+16) []) 9=0 ∧ V=5) ∨ W=18))) := by
  let Q (t : Nat) := rows.getD (b+t) []
  let a (t i : Nat) := (Q t).getD i 0
  let c (t k : Nat) := highCarry (b+t) (Q t) k
  let L4 : Nat := (R+(X+(P+1)/10)/10)/10
  let L5 : Nat := (S+L4)/10
  change (Q 16).take 7=[17,P,X,R,S,T,U] at h16
  change (Q 17).take 8=[10,7,6,4,6,6,8,Z] at h17
  change (a 16 7=5 ∨ a 16 7=14) ∧
    ((Z=9 ∧ (a 16 8=4 ∨ a 16 8=13)) ∨
     (Z=14 ∧ ((a 16 8=9 ∧ c 16 9=0 ∧ a 16 7=5) ∨ a 16 8=18)))
  have hlen16 : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have hindex (k : Nat) (hk : k<9) : k<(Q 16).length := by
    rw [hlen16]
    exact Nat.lt_of_lt_of_le hk hw9
  have p16eight : (Q 16).take 8=[17,P,X,R,S,T,U,a 16 7] := by
    rw [take_succ_getD (Q 16) 7 (hindex 7 (by decide)),h16] <;> rfl
  have p16nine : (Q 16).take 9=[17,P,X,R,S,T,U,a 16 7,a 16 8] := by
    rw [take_succ_getD (Q 16) 8 (hindex 8 (by decide)),p16eight] <;> rfl
  have p17seven : (Q 17).take 7=[10,7,6,4,6,6,8] := by
    simpa only [List.take_take] using congrArg (List.take 7) h17
  have bound4 : L4≤1 := by
    rcases hP with rfl | rfl <;> rcases hX with rfl | rfl <;>
      rcases hR with rfl | rfl <;> decide
  have low5 : L5=S/10 :=
    (retainedLowTail% carry_stable_below_nine) S L4
      (by rcases hS with rfl | rfl <;> decide) bound4
  have divS : S/10≤1 := by rcases hS with rfl | rfl <;> decide
  have low6 : (T+S/10)/10=T/10 :=
    (retainedLowTail% carry_stable_below_nine) T (S/10)
      (by rcases hT with rfl | rfl <;> decide) divS
  have divT : T/10≤1 := by rcases hT with rfl | rfl <;> decide
  have low7 : (U+T/10)/10=U/10 :=
    (retainedLowTail% carry_stable_below_nine) U (T/10)
      (by rcases hU with rfl | rfl <;> decide) divT
  have e16eight := caps_window_partial_edge width rows hc b hb
    16 (by decide) 8 (by decide) (Nat.le_trans (by decide : 8≤9) hw9)
  change partialEdgeB 16 ((Q 16).take 8) ((Q 17).take 7) (c 16 8)=true at e16eight
  rw [p16eight,p17seven] at e16eight
  have g16eight := partial_bounds _ _ _ _ e16eight
  have out16eight := moving_output 16 _ _ _ (by decide) e16eight
  have last16eight := congrArg (fun D : List Nat => D.getD 6 0) out16eight
  change (a 16 7+(U+(T+L5)/10)/10)%10+
    (U+(a 16 7+c 16 8)/10)%10=8 at last16eight
  rw [low5,low6,low7] at last16eight
  have eighth16 : a 16 7=5 ∨ a 16 7=14 :=
    moving_three_twelve_to_eight
      ⟨U,Nat.lt_succ_of_le (g16eight.1 U (by simp))⟩
      ⟨a 16 7,Nat.lt_succ_of_le (g16eight.1 (a 16 7) (by simp))⟩
      ⟨c 16 8,Nat.lt_succ_of_le g16eight.2⟩ hU last16eight
  have divU : U/10≤1 := by rcases hU with rfl | rfl <;> decide
  have modV : (a 16 7)%10≤8 := by
    rcases eighth16 with five | fourteen
    · rw [five]
      decide
    · rw [fourteen]
      decide
  have low8 : (a 16 7+U/10)/10=(a 16 7)/10 :=
    (retainedLowTail% carry_stable_below_nine) (a 16 7) (U/10) modV divU
  have e16nine := caps_window_partial_edge width rows hc b hb
    16 (by decide) 9 (by decide) hw9
  change partialEdgeB 16 ((Q 16).take 9) ((Q 17).take 8) (c 16 9)=true at e16nine
  rw [p16nine,h17] at e16nine
  have g16nine := partial_bounds _ _ _ _ e16nine
  have out16nine := moving_output 16 _ _ _ (by decide) e16nine
  have last16nine := congrArg (fun D : List Nat => D.getD 7 0) out16nine
  change (a 16 8+(a 16 7+(U+(T+L5)/10)/10)/10)%10+
    (a 16 7+(a 16 8+c 16 9)/10)%10=Z at last16nine
  rw [low5,low6,low7,low8] at last16nine
  refine ⟨eighth16,?_⟩
  rcases hZ with nine | fourteen
  · rw [nine] at last16nine
    exact Or.inl ⟨nine,moving_five_fourteen_to_nine
      ⟨a 16 7,Nat.lt_succ_of_le (g16nine.1 (a 16 7) (by simp))⟩
      ⟨a 16 8,Nat.lt_succ_of_le (g16nine.1 (a 16 8) (by simp))⟩
      ⟨c 16 9,Nat.lt_succ_of_le g16nine.2⟩ eighth16 last16nine⟩
  · rw [fourteen] at last16nine
    exact Or.inr ⟨fourteen,moving_five_fourteen_to_fourteen
      ⟨a 16 7,Nat.lt_succ_of_le (g16nine.1 (a 16 7) (by simp))⟩
      ⟨a 16 8,Nat.lt_succ_of_le (g16nine.1 (a 16 8) (by simp))⟩
      ⟨c 16 9,Nat.lt_succ_of_le g16nine.2⟩ eighth16 last16nine⟩

#print axioms caps_phase16_low_ninth_domain
end W20ScalarT240.Terminal16LowNinthDomain
