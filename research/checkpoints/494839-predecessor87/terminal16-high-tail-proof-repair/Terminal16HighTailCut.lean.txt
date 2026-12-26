import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Tail

/-!
Conditional original16 moving / original17 stationary high-tail contradiction.
All rows and high carries are the unchanged original cap rows.
Source only: native compilation, kernel replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal16HighTailCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem carry_stable_below_nine (d L : Nat)
    (hd : d%10≤8) (hL : L≤1) : (d+L)/10=d/10 := by
  omega

private theorem seven_sixteen_output_lower (r z c L U : Nat)
    (hr : r=7 ∨ r=16) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : 6≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_seven_sixteen_to_eleven (u x c : Nat)
    (hu : u=7 ∨ u=16) (hx : x≤18) (hc : c≤1)
    (he : (x+u/10)%10+(u+(x+c)/10)%10=11) : x=4 ∨ x=13 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase19_zero_three_twelve_next (z c Y : Nat)
    (hz : z≤18) (hc : c≤1) (hY : Y=3 ∨ Y=12)
    (zero : (z+c)/10=0)
    (he : (z+1)%10+(z+c)%10=Y) :
    z=1 ∨ z=5 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hY with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase19_one_three_twelve_next (z c Y : Nat)
    (hz : z≤18) (hc : c≤1) (hY : Y=3 ∨ Y=12)
    (one : (z+c)/10=1)
    (he : (z+1)%10+(z+c)%10=Y) :
    (z=11 ∧ c=0) ∨ (z=15 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hY with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase18_seven_sixteen_to_sixteen (s x c : Nat)
    (hs : s=7 ∨ s=16) (hx : x≤18) (hc : c≤1)
    (he : (x+s/10)%10+(s+(x+c)/10)%10=16) :
    (x=9 ∧ c=0) ∨ x=18 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_nine_eighteen_next_lower (x z c H L U : Nat)
    (hx : (x=9 ∧ H=0) ∨ x=18) (hz : z≤18) (hc : c≤1)
    (step : H=(z+c)/10)
    (he : (z+L)%10+(x+(z+c)/10)%10=U) : 8≤U := by
  rcases hx with nine | eighteen
  · have quotient : (z+c)/10=0 := by omega
    rw [nine.1,quotient] at he
    omega
  · have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [eighteen,bit] at he <;> omega

private theorem four_thirteen_output_upper (r z c L U : Nat)
    (hr : r=4 ∨ r=13) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : U≤14 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_four_thirteen_to_eleven (r z c : Nat)
    (hr : r=4 ∨ r=13) (hz : z≤18) (hc : c≤1)
    (he : (z+r/10)%10+(r+(z+c)/10)%10=11) :
    z=7 ∨ z=16 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase17_high_three_twelve_lowzero (z c U : Nat)
    (hz : z≤18) (hc : c≤1) (hU : U=3 ∨ U=12)
    (one : (z+c)/10=1)
    (he : z%10+(z+c)%10=U) :
    (z=11 ∧ c=1 ∧ U=3) ∨ (z=16 ∧ c=0 ∧ U=12) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hU with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase16_offset_window_lt (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤18) : b+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem phase16_profile_low_five (P X R S : Nat)
    (hP : P=2 ∨ P=11) (hX : X=5 ∨ X=14)
    (hR : R=1 ∨ R=10) (hS : S=7 ∨ S=16) :
    (S+(R+(X+(P+1)/10)/10)/10)/10=S/10 := by
  rcases hP with rfl | rfl <;> rcases hX with rfl | rfl <;>
    rcases hR with rfl | rfl <;> rcases hS with rfl | rfl <;> decide

private theorem phase16_eleven_zero_of_upper (z c : Nat)
    (hd : (z=11 ∧ c=0) ∨ (z=15 ∧ c=1)) (hu : z≤14) :
    z=11 ∧ c=0 := by
  rcases hd with h | h
  · exact h
  · omega

private theorem phase16_seven_sixteen_div_bound (s : Nat)
    (hs : s=7 ∨ s=16) : s/10≤1 := by
  rcases hs with rfl | rfl <;> decide

private theorem phase16_four_thirteen_mod_bound (x : Nat)
    (hx : x=4 ∨ x=13) : x%10≤8 := by
  rcases hx with rfl | rfl <;> decide

private theorem phase16_one_five_below_six (z : Nat)
    (hz : z=1 ∨ z=5) (lower : 6≤z) : False := by
  rcases hz with h | h <;> omega

theorem caps_phase16_high_tail_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (P X R S A B C : Nat)
    (hP : P=2 ∨ P=11) (hX : X=5 ∨ X=14)
    (hR : R=1 ∨ R=10) (hS : S=7 ∨ S=16)
    (hA : A=3 ∨ A=12) (hB : B=3 ∨ B=12) (hC : C=3 ∨ C=12)
    (h16 : (rows.getD (b+16) []).take 5=[17,P,X,R,S])
    (h17 : (rows.getD (b+17) []).take 4=[10,7,6,8])
    (h174 : highCarry (b+17) (rows.getD (b+17) []) 4=1)
    (h18 : (rows.getD (b+18) []).take 7=[1,15,12,17,A,B,C]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 5=[17,P,X,R,S] at h16
  change (Q 17).take 4=[10,7,6,8] at h17
  change c 17 4=1 at h174
  change (Q 18).take 7=[1,15,12,17,A,B,C] at h18
  have hlen (s : Nat) (hs : s≤18) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (phase16_offset_window_lt b s hb hs)).source_length
  have hindex (s : Nat) (hs : s≤18) (k : Nat) (hk : k<8) :
      k<(Q s).length := by
    rw [hlen s hs]
    exact Nat.lt_of_lt_of_le hk hw8
  have hdepth (k : Nat) (hk : k≤8) : k≤width :=
    Nat.le_trans hk hw8
  have p16_6 : (Q 16).take 6=[17,P,X,R,S,a 16 5] := by
    rw [take_succ_getD (Q 16) 5
      (hindex 16 (by decide) 5 (by decide)),h16] <;> rfl
  have p16_7 : (Q 16).take 7=[17,P,X,R,S,a 16 5,a 16 6] := by
    rw [take_succ_getD (Q 16) 6
      (hindex 16 (by decide) 6 (by decide)),p16_6] <;> rfl
  have p16_8 : (Q 16).take 8=[17,P,X,R,S,a 16 5,a 16 6,a 16 7] := by
    rw [take_succ_getD (Q 16) 7
      (hindex 16 (by decide) 7 (by decide)),p16_7] <;> rfl
  have p17_5 : (Q 17).take 5=[10,7,6,8,a 17 4] := by
    rw [take_succ_getD (Q 17) 4
      (hindex 17 (by decide) 4 (by decide)),h17] <;> rfl
  have p17_6 : (Q 17).take 6=[10,7,6,8,a 17 4,a 17 5] := by
    rw [take_succ_getD (Q 17) 5
      (hindex 17 (by decide) 5 (by decide)),p17_5] <;> rfl
  have p17_7 : (Q 17).take 7=[10,7,6,8,a 17 4,a 17 5,a 17 6] := by
    rw [take_succ_getD (Q 17) 6
      (hindex 17 (by decide) 6 (by decide)),p17_6] <;> rfl
  have p18_5 : (Q 18).take 5=[1,15,12,17,A] := by
    simpa [List.take_take] using congrArg (fun T : List Nat => T.take 5) h18
  have p18_6 : (Q 18).take 6=[1,15,12,17,A,B] := by
    simpa [List.take_take] using congrArg (fun T : List Nat => T.take 6) h18
  have e17_5 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 5 (by decide) (hdepth 5 (by decide))
  change partialEdgeB 17 ((Q 17).take 5) ((Q 18).take 5) (c 17 5)=true at e17_5
  rw [p17_5,p18_5] at e17_5
  have g17_5 := partial_bounds _ _ _ _ e17_5
  have out17_5 := stationary_output 17 _ _ _ (by decide) e17_5
  have eq17_5 := congrArg (fun T : List Nat => T.getD 4 0) out17_5
  change (a 17 4)%10+(a 17 4+c 17 5)%10=A at eq17_5
  have step17_4 := high_carry_step (b+17) (Q 17) 4
    (hindex 17 (by decide) 4 (by decide))
  change c 17 4=(a 17 4+c 17 5)/10 at step17_4
  have e17_6 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 6 (by decide) (hdepth 6 (by decide))
  change partialEdgeB 17 ((Q 17).take 6) ((Q 18).take 6) (c 17 6)=true at e17_6
  rw [p17_6,p18_6] at e17_6
  have g17_6 := partial_bounds _ _ _ _ e17_6
  have out17_6 := stationary_output 17 _ _ _ (by decide) e17_6
  have eq17_6 := congrArg (fun T : List Nat => T.getD 5 0) out17_6
  change (a 17 5+(a 17 4)/10)%10+(a 17 5+c 17 6)%10=B at eq17_6
  have step17_5 := high_carry_step (b+17) (Q 17) 5
    (hindex 17 (by decide) 5 (by decide))
  change c 17 5=(a 17 5+c 17 6)/10 at step17_5
  have e17_7 := caps_window_partial_edge width rows hc b hb
    17 (by decide) 7 (by decide) (hdepth 7 (by decide))
  change partialEdgeB 17 ((Q 17).take 7) ((Q 18).take 7) (c 17 7)=true at e17_7
  rw [p17_7,h18] at e17_7
  have g17_7 := partial_bounds _ _ _ _ e17_7
  have out17_7 := stationary_output 17 _ _ _ (by decide) e17_7
  have eq17_7 := congrArg (fun T : List Nat => T.getD 6 0) out17_7
  change (a 17 6+(a 17 5+(a 17 4)/10)/10)%10+(a 17 6+c 17 7)%10=C at eq17_7
  have step17_6 := high_carry_step (b+17) (Q 17) 6
    (hindex 17 (by decide) 6 (by decide))
  change c 17 6=(a 17 6+c 17 7)/10 at step17_6
  have fifth17 := phase17_high_three_twelve_lowzero (a 17 4) (c 17 5) A
    (g17_5.1 _ (by simp)) g17_5.2 hA
    (step17_4.symm.trans h174) eq17_5
  have e16_6 := caps_window_partial_edge width rows hc b hb
    16 (by decide) 6 (by decide) (hdepth 6 (by decide))
  change partialEdgeB 16 ((Q 16).take 6) ((Q 17).take 5) (c 16 6)=true at e16_6
  rw [p16_6,p17_5] at e16_6
  have g16_6 := partial_bounds _ _ _ _ e16_6
  have out16_6 := moving_output 16 _ _ _ (by decide) e16_6
  have eq16_6 := congrArg (fun T : List Nat => T.getD 4 0) out16_6
  change (a 16 5+(S+(R+(X+(P+1)/10)/10)/10)/10)%10+(S+(a 16 5+c 16 6)/10)%10=a 17 4 at eq16_6
  have e16_7 := caps_window_partial_edge width rows hc b hb
    16 (by decide) 7 (by decide) (hdepth 7 (by decide))
  change partialEdgeB 16 ((Q 16).take 7) ((Q 17).take 6) (c 16 7)=true at e16_7
  rw [p16_7,p17_6] at e16_7
  have g16_7 := partial_bounds _ _ _ _ e16_7
  have out16_7 := moving_output 16 _ _ _ (by decide) e16_7
  have eq16_7 := congrArg (fun T : List Nat => T.getD 5 0) out16_7
  change (a 16 6+(a 16 5+(S+(R+(X+(P+1)/10)/10)/10)/10)/10)%10+(a 16 5+(a 16 6+c 16 7)/10)%10=a 17 5 at eq16_7
  have e16_8 := caps_window_partial_edge width rows hc b hb
    16 (by decide) 8 (by decide) (hdepth 8 (by decide))
  change partialEdgeB 16 ((Q 16).take 8) ((Q 17).take 7) (c 16 8)=true at e16_8
  rw [p16_8,p17_7] at e16_8
  have g16_8 := partial_bounds _ _ _ _ e16_8
  have out16_8 := moving_output 16 _ _ _ (by decide) e16_8
  have eq16_8 := congrArg (fun T : List Nat => T.getD 6 0) out16_8
  change (a 16 7+(a 16 6+(a 16 5+(S+(R+(X+(P+1)/10)/10)/10)/10)/10)/10)%10+(a 16 6+(a 16 7+c 16 8)/10)%10=a 17 6 at eq16_8
  have low5 := phase16_profile_low_five P X R S hP hX hR hS
  rw [low5] at eq16_6 eq16_7 eq16_8
  have step16_6 := high_carry_step (b+16) (Q 16) 6
    (hindex 16 (by decide) 6 (by decide))
  change c 16 6=(a 16 6+c 16 7)/10 at step16_6
  rcases fifth17 with eleven | sixteen
  · have sixth16 := phase18_seven_sixteen_to_eleven
      S (a 16 5) (c 16 6) hS
      (g16_6.1 _ (by simp)) g16_6.2
      (by simpa only [eleven.1] using eq16_6)
    have upper17 := four_thirteen_output_upper
      (a 16 5) (a 16 6) (c 16 7)
      ((a 16 5+S/10)/10) (a 17 5)
      sixth16 (g16_7.1 _ (by simp)) g16_7.2 eq16_7
    have sixth17domain := phase19_one_three_twelve_next (a 17 5) (c 17 6) B
      (g17_6.1 _ (by simp)) g17_6.2 hB
      (step17_5.symm.trans eleven.2.1)
      (by simpa only [eleven.1] using eq17_6)
    have sixth17 := phase16_eleven_zero_of_upper
      (a 17 5) (c 17 6) sixth17domain upper17
    have carryfive := phase16_seven_sixteen_div_bound S hS
    have stablesix := carry_stable_below_nine (a 16 5) (S/10)
      (phase16_four_thirteen_mod_bound (a 16 5) sixth16) carryfive
    have eq := eq16_7
    rw [stablesix,sixth17.1] at eq
    have seventh16 := phase18_four_thirteen_to_eleven
      (a 16 5) (a 16 6) (c 16 7) sixth16
      (g16_7.1 _ (by simp)) g16_7.2 eq
    have lower17 := seven_sixteen_output_lower
      (a 16 6) (a 16 7) (c 16 8)
      ((a 16 6+(a 16 5+S/10)/10)/10) (a 17 6)
      seventh16 (g16_8.1 _ (by simp)) g16_8.2 eq16_8
    have seventh17 := phase19_zero_three_twelve_next (a 17 6) (c 17 7) C
      (g17_7.1 _ (by simp)) g17_7.2 hC
      (step17_6.symm.trans sixth17.2)
      (by simpa only [eleven.1,sixth17.1] using eq17_7)
    exact phase16_one_five_below_six (a 17 6) seventh17 lower17
  · have sixth16 := phase18_seven_sixteen_to_sixteen
      S (a 16 5) (c 16 6) hS
      (g16_6.1 _ (by simp)) g16_6.2
      (by simpa only [sixteen.1] using eq16_6)
    have lower17 := phase18_nine_eighteen_next_lower
      (a 16 5) (a 16 6) (c 16 7) (c 16 6)
      ((a 16 5+S/10)/10) (a 17 5)
      sixth16 (g16_7.1 _ (by simp)) g16_7.2 step16_6 eq16_7
    have sixth17 := phase19_zero_three_twelve_next (a 17 5) (c 17 6) B
      (g17_6.1 _ (by simp)) g17_6.2 hB
      (step17_5.symm.trans sixteen.2.1)
      (by simpa only [sixteen.1] using eq17_6)
    exact phase16_one_five_below_six (a 17 5) sixth17
      (Nat.le_trans (by decide : 6≤8) lower17)

#print axioms caps_phase16_high_tail_impossible
end W20ScalarT240.Terminal16HighTailCut
