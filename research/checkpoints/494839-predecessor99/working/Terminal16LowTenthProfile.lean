import P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport
import P196.W20ScalarT240.Terminal16LowTenthSupport

namespace W20ScalarT240.Terminal16LowTenthProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport
open Terminal16LowTenthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase16_low_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw10 : 10≤width)
    (P X R S T U V W Z : Nat) (hV : V=5 ∨ V=14)
    (h16 : (rows.getD (b+16) []).take 9=[17,P,X,R,S,T,U,V,W])
    (h17 : (rows.getD (b+17) []).take 9=[10,7,6,4,6,6,8,Z,13])
    (branches : (Z=9 ∧ (W=4 ∨ W=13)) ∨
      (Z=14 ∧ ((W=9 ∧ highCarry (b+16) (rows.getD (b+16) []) 9=0 ∧ V=5) ∨ W=18))) :
    let A := (rows.getD (b+16) []).getD 9 0
    (Z=9 ∧ ((W=4 ∧ A=9 ∧ highCarry (b+16) (rows.getD (b+16) []) 10=0 ∧
       lowCarry (b+16) (rows.getD (b+16) []) 10=0) ∨ A=18)) ∨
    (Z=14 ∧ ((W=9 ∧ A=4) ∨ (W=18 ∧ (A=4 ∨ A=13)))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 9=[17,P,X,R,S,T,U,V,W] at h16
  change (Q 17).take 9=[10,7,6,4,6,6,8,Z,13] at h17
  change (Z=9 ∧ (W=4 ∨ W=13)) ∨
    (Z=14 ∧ ((W=9 ∧ c 16 9=0 ∧ V=5) ∨ W=18)) at branches
  have hlen16 : (Q 16).length=width :=
    (caps_head_data width rows hc (b+16)
      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have index9 : 9<(Q 16).length := by
    rw [hlen16]
    exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10
  have p16ten : (Q 16).take 10=[17,P,X,R,S,T,U,V,W,a 16 9] := by
    rw [take_succ_getD (Q 16) 9 index9,h16] <;> rfl
  have e16ten := caps_window_partial_edge width rows hc b hb
    16 (by decide) 10 (by decide) hw10
  change partialEdgeB 16 ((Q 16).take 10) ((Q 17).take 9) (c 16 10)=true at e16ten
  rw [p16ten,h17] at e16ten
  have g16ten := partial_bounds _ _ _ _ e16ten
  have out16ten := moving_output 16 _ _ _ (by decide) e16ten
  have eq16ten := congrArg (fun K : List Nat => K.getD 8 0) out16ten
  let L : Nat := (norm [17,P,X,R,S,T,U,V] 1).2
  change (a 16 9+(W+L)/10)%10+(W+(a 16 9+c 16 10)/10)%10=13 at eq16ten
  have prefix_bound : ∀ x∈([17,P,X,R,S,T,U,V] : List Nat),x≤18 := by
    intro x hx
    exact g16ten.1 x (List.mem_of_mem_take
      (show x∈([17,P,X,R,S,T,U,V,W,a 16 9] : List Nat).take 8 from hx))
  have hL : L≤1 :=
    norm_carry_le_one [17,P,X,R,S,T,U,V] 1 prefix_bound (by decide)
  have lowport : leftLow (b+16) (cut (b+16))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  rcases branches with nine | fourteen
  · have found := moving_four_thirteen_to_thirteen
      ⟨W,Nat.lt_succ_of_le (g16ten.1 W (by simp))⟩
      ⟨a 16 9,Nat.lt_succ_of_le (g16ten.1 (a 16 9) (by simp))⟩
      ⟨c 16 10,Nat.lt_succ_of_le g16ten.2⟩
      ⟨L,Nat.lt_succ_of_le hL⟩ nine.2 eq16ten
    refine Or.inl ⟨nine.1,?_⟩
    rcases found with special | eighteen
    · refine Or.inl ⟨special.1,special.2.1,special.2.2.1,?_⟩
      unfold lowCarry
      rw [p16ten,lowport]
      change (a 16 9+(W+L)/10)/10=0
      exact special.2.2.2
    · exact Or.inr eighteen
  · refine Or.inr ⟨fourteen.1,?_⟩
    rcases fourteen.2 with special | eighteen
    · rcases special with ⟨w9,h169,v5⟩
      let L7 : Nat := (norm [17,P,X,R,S,T,U] 1).2
      have bound7 : ∀ x∈([17,P,X,R,S,T,U] : List Nat),x≤18 := by
        intro x hx
        exact prefix_bound x (List.mem_of_mem_take
          (show x∈([17,P,X,R,S,T,U,V] : List Nat).take 7 from hx))
      have hL7 : L7≤1 :=
        norm_carry_le_one [17,P,X,R,S,T,U] 1 bound7 (by decide)
      have lowzero : L=0 := by
        change (V+L7)/10=0
        rw [v5]
        omega
      have step9 := high_carry_step (b+16) (Q 16) 9 index9
      change c 16 9=(a 16 9+c 16 10)/10 at step9
      rw [w9,lowzero] at eq16ten
      have found := moving_nine_zero_to_thirteen
        ⟨a 16 9,Nat.lt_succ_of_le (g16ten.1 (a 16 9) (by simp))⟩
        ⟨c 16 10,Nat.lt_succ_of_le g16ten.2⟩ (step9.symm.trans h169) eq16ten
      exact Or.inl ⟨w9,found⟩
    · rw [eighteen] at eq16ten
      have found := moving_eighteen_to_thirteen
        ⟨a 16 9,Nat.lt_succ_of_le (g16ten.1 (a 16 9) (by simp))⟩
        ⟨c 16 10,Nat.lt_succ_of_le g16ten.2⟩
        ⟨L,Nat.lt_succ_of_le hL⟩ eq16ten
      exact Or.inr ⟨eighteen,found⟩

#print axioms caps_phase16_low_tenth_profile
end W20ScalarT240.Terminal16LowTenthProfile
