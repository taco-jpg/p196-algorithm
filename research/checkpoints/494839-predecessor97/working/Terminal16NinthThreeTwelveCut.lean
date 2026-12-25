import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal18HighNinthShiftSupport

namespace W20ScalarT240.Terminal16NinthThreeTwelveCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal18HighNinthShiftSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_ninth_three_twelve_thirteen_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (P X R S T U V W : Nat) (hW : W=3 ∨ W=12)
    (h16 : (rows.getD (b+16) []).take 9=[17,P,X,R,S,T,U,V,W])
    (h17 : (rows.getD (b+17) []).take 9=[10,7,6,8,11,11,8,4,13])
    (h179 : highCarry (b+17) (rows.getD (b+17) []) 9=1) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 9=[17,P,X,R,S,T,U,V,W] at h16
  change (Q 17).take 9=[10,7,6,8,11,11,8,4,13] at h17
  change c 17 9=1 at h179
  have hlen16 : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have index9 : 9<(Q 16).length := by
    rw [hlen16]
    exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10
  have p16_10 : (Q 16).take 10=[17,P,X,R,S,T,U,V,W,a 16 9] := by
    rw [take_succ_getD (Q 16) 9 index9,h16] <;> rfl
  have e16_10 := caps_window_partial_edge width rows hc b hb
    16 (by decide) 10 (by decide) hw10
  change partialEdgeB 16 ((Q 16).take 10) ((Q 17).take 9) (c 16 10)=true at e16_10
  rw [p16_10,h17] at e16_10
  have g16_10 := partial_bounds _ _ _ _ e16_10
  have out16_10 := moving_output 16 _ _ _ (by decide) e16_10
  have eq16_10 := congrArg (fun K : List Nat => K.getD 8 0) out16_10
  let L : Nat := (norm [17,P,X,R,S,T,U,V] 1).2
  change (a 16 9+(W+L)/10)%10+(W+(a 16 9+c 16 10)/10)%10=13 at eq16_10
  have prefix_bound : ∀ x∈([17,P,X,R,S,T,U,V] : List Nat),x≤18 := by
    intro x hx
    exact g16_10.1 x (List.mem_of_mem_take
      (show x∈([17,P,X,R,S,T,U,V,W,a 16 9] : List Nat).take 8 from hx))
  have hL : L≤1 :=
    norm_carry_le_one [17,P,X,R,S,T,U,V] 1 prefix_bound (by decide)
  have exact_nine := moving_three_twelve_to_thirteen
    ⟨W,Nat.lt_succ_of_le (g16_10.1 W (by simp))⟩
    ⟨a 16 9,Nat.lt_succ_of_le (g16_10.1 (a 16 9) (by simp))⟩
    ⟨c 16 10,Nat.lt_succ_of_le g16_10.2⟩
    ⟨L,Nat.lt_succ_of_le hL⟩ hW eq16_10
  change W=3 ∧ a 16 9=9 ∧ c 16 10=1 ∧
    (W+L)/10=0 ∧ (a 16 9+c 16 10)/10=1 at exact_nine
  have lowport : leftLow (b+16) (cut (b+16))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have low10 : lowCarry (b+16) (Q 16) 10=0 := by
    unfold lowCarry
    rw [p16_10,lowport]
    change (a 16 9+(W+L)/10)/10=0
    rw [exact_nine.2.1,exact_nine.2.2.2.1]
  have edge16 : edgeB width (b+16) (Q 16) (Q 17)=true := by
    have he := caps_edge width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    have next : (b+16+1)%240=b+17 := by
      rcases hb with rfl | rfl | rfl <;> decide
    simpa only [next] using he
  exact MovingNineTail.moving_nine_tail_dual_impossible
    width (b+16) (b+17) (Q 16) (Q 17) 10 edge16
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by decide) hw10 exact_nine.2.1 low10 exact_nine.2.2.1 h179

#print axioms caps_phase16_ninth_three_twelve_thirteen_impossible
end W20ScalarT240.Terminal16NinthThreeTwelveCut
