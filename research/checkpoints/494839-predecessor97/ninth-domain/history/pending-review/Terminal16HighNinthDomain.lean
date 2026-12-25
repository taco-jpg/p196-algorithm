import P196.W20ScalarT240.Terminal18HighFirstSix
import P196.W20ScalarT240.Terminal18HighNinthSupport

/-! The original16 eighth and ninth domains from the same original17 eight-prefix.
The two moving edges use source depths8 and9. Existing compiled scalar declarations
are referenced without copying their proofs. -/
namespace W20ScalarT240.Terminal16HighNinthDomain
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
open W20ScalarT240.Terminal18HighNinthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_high_ninth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw9 : 9≤width)
    (P X R S T U : Nat)
    (hP : P=2 ∨ P=11) (hX : X=5 ∨ X=14)
    (hR : R=1 ∨ R=10) (hS : S=7 ∨ S=16)
    (hT : T=4 ∨ T=13) (hU : U=7 ∨ U=16)
    (h16 : (rows.getD (b+16) []).take 7=[17,P,X,R,S,T,U])
    (h17 : (rows.getD (b+17) []).take 8=[10,7,6,8,11,11,8,4]) :
    ((rows.getD (b+16) []).getD 7 0=1 ∨
      (rows.getD (b+16) []).getD 7 0=10) ∧
    ((rows.getD (b+16) []).getD 8 0=3 ∨
      (rows.getD (b+16) []).getD 8 0=12) := by
  let Q (t : Nat) := rows.getD (b+t) []
  let a (t i : Nat) := (Q t).getD i 0
  let c (t k : Nat) := highCarry (b+t) (Q t) k
  let L5 : Nat := (S+(R+(X+(P+1)/10)/10)/10)/10
  change (Q 16).take 7=[17,P,X,R,S,T,U] at h16
  change (Q 17).take 8=[10,7,6,8,11,11,8,4] at h17
  change (a 16 7=1 ∨ a 16 7=10) ∧ (a 16 8=3 ∨ a 16 8=12)
  have hb16 : b+16<240 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hlen16 : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16) hb16).source_length
  have hindex (k : Nat) (hk : k<9) : k<(Q 16).length := by
    rw [hlen16]
    exact Nat.lt_of_lt_of_le hk hw9
  have p16eight : (Q 16).take 8=[17,P,X,R,S,T,U,a 16 7] := by
    rw [take_succ_getD (Q 16) 7 (hindex 7 (by decide)),h16] <;> rfl
  have p16nine : (Q 16).take 9=[17,P,X,R,S,T,U,a 16 7,a 16 8] := by
    rw [take_succ_getD (Q 16) 8 (hindex 8 (by decide)),p16eight] <;> rfl
  have p17seven : (Q 17).take 7=[10,7,6,8,11,11,8] := by
    simpa only [List.take_take] using congrArg (List.take 7) h17
  have low5 : L5=S/10 :=
    (retainedHighTail% phase16_profile_low_five) P X R S hP hX hR hS
  have divS : S/10≤1 := by
    rcases hS with rfl | rfl <;> decide
  have modT : T%10≤8 := by
    rcases hT with rfl | rfl <;> decide
  have low6 : (T+S/10)/10=T/10 :=
    (retainedHighTail% carry_stable_below_nine) T (S/10) modT divS
  have divT : T/10≤1 := by
    rcases hT with rfl | rfl <;> decide
  have modU : U%10≤8 := by
    rcases hU with rfl | rfl <;> decide
  have low7 : (U+T/10)/10=U/10 :=
    (retainedHighTail% carry_stable_below_nine) U (T/10) modU divT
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
  have eighth16 : a 16 7=1 ∨ a 16 7=10 :=
    moving_seven_sixteen_to_eight
      ⟨U,Nat.lt_succ_of_le (g16eight.1 U (by simp))⟩
      ⟨a 16 7,Nat.lt_succ_of_le (g16eight.1 (a 16 7) (by simp))⟩
      ⟨c 16 8,Nat.lt_succ_of_le g16eight.2⟩ hU last16eight
  have divU : U/10≤1 := by
    rcases hU with rfl | rfl <;> decide
  have modV : (a 16 7)%10≤8 := by
    rcases eighth16 with one | ten
    · rw [one]
      decide
    · rw [ten]
      decide
  have low8 : (a 16 7+U/10)/10=(a 16 7)/10 :=
    (retainedHighTail% carry_stable_below_nine) (a 16 7) (U/10) modV divU
  have e16nine := caps_window_partial_edge width rows hc b hb
    16 (by decide) 9 (by decide) hw9
  change partialEdgeB 16 ((Q 16).take 9) ((Q 17).take 8) (c 16 9)=true at e16nine
  rw [p16nine,h17] at e16nine
  have g16nine := partial_bounds _ _ _ _ e16nine
  have out16nine := moving_output 16 _ _ _ (by decide) e16nine
  have last16nine := congrArg (fun D : List Nat => D.getD 7 0) out16nine
  change (a 16 8+(a 16 7+(U+(T+L5)/10)/10)/10)%10+
    (a 16 7+(a 16 8+c 16 9)/10)%10=4 at last16nine
  rw [low5,low6,low7,low8] at last16nine
  have ninth16 : a 16 8=3 ∨ a 16 8=12 :=
    moving_one_ten_to_four
      ⟨a 16 7,Nat.lt_succ_of_le (g16nine.1 (a 16 7) (by simp))⟩
      ⟨a 16 8,Nat.lt_succ_of_le (g16nine.1 (a 16 8) (by simp))⟩
      ⟨c 16 9,Nat.lt_succ_of_le g16nine.2⟩ eighth16 last16nine
  exact ⟨eighth16,ninth16⟩

#print axioms caps_phase16_high_ninth_domain
end W20ScalarT240.Terminal16HighNinthDomain
