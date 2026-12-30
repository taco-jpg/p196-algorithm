import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlier

/-!
Original31 fifth-prefix and original36 fifth15 force four paired future histories.
Every carry is attached to the original row. No selected A or B history is assumed.
Source only: independent review and native verification are pending.
-/
namespace W20ScalarT240.Terminal31Phase36FifteenProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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


private theorem phase32_fifth_lower (X c Y : Nat)
    (hX : X≤18) (hc : c≤1)
    (he : X%10+(7+(X+c)/10)%10=Y) : 7≤Y := by
  have quotient : (X+c)/10=0 ∨ (X+c)/10=1 := by omega
  rcases quotient with hq | hq <;> simp [hq] at he <;> omega

private theorem phase35_fifteen_inverse (T c : Nat)
    (hT : T≤18) (hc : c≤1)
    (he : (T+1)%10+(T+c)%10=15) :
    (T=7 ∨ T=17) ∧ c=0 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase34_seven_sources (K Z c T : Nat)
    (hK : K=14 ∨ K=15) (hZ : Z≤18) (hc : c≤1)
    (hT : T=7 ∨ T=17)
    (he : (Z+1)%10+(K+(Z+c)/10)%10=T) :
    T=7 ∧ ((K=14 ∧ (Z=2 ∨ Z=11)) ∨
      (K=15 ∧ (Z=1 ∨ Z=10))) := by
  have quotient : (Z+c)/10=0 ∨ (Z+c)/10=1 := by omega
  rcases hK with rfl | rfl <;> rcases quotient with hq | hq <;>
    simp [hq] at he <;> omega

private theorem phase33_original_inverse (Y c E Z : Nat)
    (hY : 7≤Y) (hY' : Y≤18) (hc : c≤1) (hE : E≤1)
    (hstep : E=(Y+c)/10)
    (he : Y%10+(Y+c)%10=Z)
    (hback : (14+E=14 ∧ (Z=2 ∨ Z=11)) ∨
      (14+E=15 ∧ (Z=1 ∨ Z=10))) :
    (Y=10 ∧ c=1 ∧ Z=1) ∨ (Y=15 ∧ c=0 ∧ Z=10) := by
  have bits : E=0 ∨ E=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase32_original_inverse (X c Y : Nat)
    (hX : X≤18) (hc : c≤1) (hY : Y=10 ∨ Y=15)
    (he : X%10+(7+(X+c)/10)%10=Y) :
    (Y=10 ∧ (X=3 ∨ X=12)) ∨ (Y=15 ∧ (X=8 ∨ X=17)) := by
  have quotient : (X+c)/10=0 ∨ (X+c)/10=1 := by omega
  rcases hY with rfl | rfl <;> rcases quotient with hq | hq <;>
    simp [hq] at he <;> omega

private theorem phase31_original_inverse (D c X : Nat)
    (hc : c≤1) (hzero : (D+c)/10=0)
    (hX : X=3 ∨ X=8 ∨ X=12 ∨ X=17)
    (he : (D+1)%10+(D+c)%10=X) :
    (D=1 ∧ c=0 ∧ X=3) ∨ (D=3 ∧ c=1 ∧ X=8) ∨
    (D=5 ∧ c=1 ∧ X=12) ∨ (D=8 ∧ c=0 ∧ X=17) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem paired_future_join (D c X Y e Z T f : Nat)
    (h31 : (D=1 ∧ c=0 ∧ X=3) ∨ (D=3 ∧ c=1 ∧ X=8) ∨
      (D=5 ∧ c=1 ∧ X=12) ∨ (D=8 ∧ c=0 ∧ X=17))
    (h32 : (Y=10 ∧ (X=3 ∨ X=12)) ∨ (Y=15 ∧ (X=8 ∨ X=17)))
    (h33 : (Y=10 ∧ e=1 ∧ Z=1) ∨ (Y=15 ∧ e=0 ∧ Z=10))
    (h35 : T=7 ∧ f=0) :
    (D,c,X,Y,e,Z,T,f) ∈
      [(1,0,3,10,1,1,7,0),(3,1,8,15,0,10,7,0),
       (5,1,12,10,1,1,7,0),(8,0,17,15,0,10,7,0)] := by
  rcases h35 with ⟨rfl,rfl⟩
  rcases h31 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases h33 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp_all


theorem caps_phase31_ten_nine_thirteen_phase36_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h365 : (rows.getD (b+36) []).getD 4 0=15) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s j : Nat) := highCarry (b+s) (Q s) j
    (Q 32).take 5=[18,1,2,0,7] ∧
    (Q 33).take 4=[10,3,2,7] ∧
    (Q 34).take 4=[1,7,4,15] ∧
    (Q 35).take 4=[6,8,11,10] ∧
    (a 31 5,c 31 6,a 32 5,a 33 4,c 33 5,a 34 4,a 35 4,c 35 5) ∈
      [(1,0,3,10,1,1,7,0),(3,1,8,15,0,10,7,0),
       (5,1,12,10,1,1,7,0),(8,0,17,15,0,10,7,0)] := by
  have hw6 := caps_width_six width rows hc
  have high315 :=
    Terminal31TenNineThirteenEarlier.caps_phase31_ten_nine_thirteen_carry
      width rows hc b hb h31
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s j : Nat) := highCarry (b+s) (Q s) j
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change a 36 4=15 at h365
  change c 31 5=0 at high315
  change (Q 32).take 5=[18,1,2,0,7] ∧
    (Q 33).take 4=[10,3,2,7] ∧
    (Q 34).take 4=[1,7,4,15] ∧
    (Q 35).take 4=[6,8,11,10] ∧
    (a 31 5,c 31 6,a 32 5,a 33 4,c 33 5,a 34 4,a 35 4,c 35 5) ∈
      [(1,0,3,10,1,1,7,0),(3,1,8,15,0,10,7,0),
       (5,1,12,10,1,1,7,0),(8,0,17,15,0,10,7,0)]
  have hroom (s : Nat) (hs : s≤36) : 6≤(Q s).length := by
    have hlen := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hlen
    rw [hlen]
    exact hw6
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤6) hw6
  have e31five := caps_window_partial_edge width rows hc b hb 31 (by decide) 5 (by decide) hw5
  change partialEdgeB 31 ((Q 31).take 5) ((Q 32).take 5) (c 31 5)=true at e31five
  rw [h31,high315] at e31five
  have out31five := stationary_output 31 _ _ _ (by decide) e31five
  change [18,1,2,0,7]=(Q 32).take 5 at out31five
  have p32five : (Q 32).take 5=[18,1,2,0,7] := out31five.symm
  have p31six : (Q 31).take 6=[8,10,10,9,13,a 31 5] := by
    rw [take_succ_getD (Q 31) 5
      (Nat.lt_of_lt_of_le (by decide : 5<6) (hroom 31 (by decide))),h31] <;> rfl
  have p32six : (Q 32).take 6=[18,1,2,0,7,a 32 5] := by
    rw [take_succ_getD (Q 32) 5
      (Nat.lt_of_lt_of_le (by decide : 5<6) (hroom 32 (by decide))),p32five] <;> rfl
  have e31six := caps_window_partial_edge width rows hc b hb 31 (by decide) 6 (by decide) hw6
  change partialEdgeB 31 ((Q 31).take 6) ((Q 32).take 6) (c 31 6)=true at e31six
  rw [p31six,p32six] at e31six
  have g31six := partial_bounds _ _ _ _ e31six
  have out31six := stationary_output 31 _ _ _ (by decide) e31six
  have last31six := congrArg (fun P : List Nat => P.getD 5 0) out31six
  change (a 31 5+1)%10+(a 31 5+c 31 6)%10=a 32 5 at last31six
  have step315 := high_carry_step (b+31) (Q 31) 5
    (Nat.lt_of_lt_of_le (by decide : 5<6) (hroom 31 (by decide)))
  change c 31 5=(a 31 5+c 31 6)/10 at step315
  have zero315 : (a 31 5+c 31 6)/10=0 := step315.symm.trans high315
  have e32five := caps_window_partial_edge width rows hc b hb 32 (by decide) 5 (by decide) hw5
  change partialEdgeB 32 ((Q 32).take 5) ((Q 33).take 4) (c 32 5)=true at e32five
  rw [p32five] at e32five
  have g32five := partial_bounds _ _ _ _ e32five
  have bit325 : c 32 5=0 ∨ c 32 5=1 := by
    have bound := g32five.2
    omega
  have out32five := moving_output 32 _ _ _ (by decide) e32five
  have p33four : (Q 33).take 4=[10,3,2,7] := by
    rcases bit325 with hzero | hone
    · rw [hzero] at out32five
      change [10,3,2,7]=(Q 33).take 4 at out32five
      exact out32five.symm
    · rw [hone] at out32five
      change [10,3,2,7]=(Q 33).take 4 at out32five
      exact out32five.symm
  have p33five : (Q 33).take 5=[10,3,2,7,a 33 4] := by
    rw [take_succ_getD (Q 33) 4
      (Nat.lt_of_lt_of_le (by decide : 4<6) (hroom 33 (by decide))),p33four] <;> rfl
  have e32six := caps_window_partial_edge width rows hc b hb 32 (by decide) 6 (by decide) hw6
  change partialEdgeB 32 ((Q 32).take 6) ((Q 33).take 5) (c 32 6)=true at e32six
  rw [p32six,p33five] at e32six
  have g32six := partial_bounds _ _ _ _ e32six
  have out32six := moving_output 32 _ _ _ (by decide) e32six
  have last32six := congrArg (fun P : List Nat => P.getD 4 0) out32six
  change (a 32 5)%10+(7+(a 32 5+c 32 6)/10)%10=a 33 4 at last32six
  have lower33 : 7≤a 33 4 := phase32_fifth_lower _ _ _
    (g32six.1 _ (by simp)) g32six.2 last32six

  have e33four := caps_window_partial_edge width rows hc b hb 33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33 ((Q 33).take 4) ((Q 34).take 4) (c 33 4)=true at e33four
  rw [p33four] at e33four
  have g33four := partial_bounds _ _ _ _ e33four
  have bit334 : c 33 4=0 ∨ c 33 4=1 := by
    have bound := g33four.2
    omega
  have out33four := stationary_output 33 _ _ _ (by decide) e33four
  have p34four : (Q 34).take 4=[1,7,4,14+c 33 4] := by
    rcases bit334 with hzero | hone
    · rw [hzero] at out33four ⊢
      change [1,7,4,14]=(Q 34).take 4 at out33four
      exact out33four.symm
    · rw [hone] at out33four ⊢
      change [1,7,4,15]=(Q 34).take 4 at out33four
      exact out33four.symm
  have p34five : (Q 34).take 5=[1,7,4,14+c 33 4,a 34 4] := by
    rw [take_succ_getD (Q 34) 4
      (Nat.lt_of_lt_of_le (by decide : 4<6) (hroom 34 (by decide))),p34four] <;> rfl
  have e33five := caps_window_partial_edge width rows hc b hb 33 (by decide) 5 (by decide) hw5
  change partialEdgeB 33 ((Q 33).take 5) ((Q 34).take 5) (c 33 5)=true at e33five
  rw [p33five,p34five] at e33five
  have g33five := partial_bounds _ _ _ _ e33five
  have out33five := stationary_output 33 _ _ _ (by decide) e33five
  have last33five := congrArg (fun P : List Nat => P.getD 4 0) out33five
  change (a 33 4)%10+(a 33 4+c 33 5)%10=a 34 4 at last33five
  have step334 := high_carry_step (b+33) (Q 33) 4
    (Nat.lt_of_lt_of_le (by decide : 4<6) (hroom 33 (by decide)))
  change c 33 4=(a 33 4+c 33 5)/10 at step334
  have e34four := caps_window_partial_edge width rows hc b hb 34 (by decide) 4 (by decide) hw4
  change partialEdgeB 34 ((Q 34).take 4) ((Q 35).take 4) (c 34 4)=true at e34four
  rw [p34four] at e34four
  have g34four := partial_bounds _ _ _ _ e34four
  have bit344 : c 34 4=0 ∨ c 34 4=1 := by
    have bound := g34four.2
    omega
  have out34four := stationary_output 34 _ _ _ (by decide) e34four

  have p35four : (Q 35).take 4=[6,8,11,(14+c 33 4)%10+5] := by
    rcases bit334 with h334 | h334 <;> rcases bit344 with h344 | h344
    · rw [h334,h344] at out34four
      rw [h334]
      change [6,8,11,9]=(Q 35).take 4 at out34four
      exact out34four.symm
    · rw [h334,h344] at out34four
      rw [h334]
      change [6,8,11,9]=(Q 35).take 4 at out34four
      exact out34four.symm
    · rw [h334,h344] at out34four
      rw [h334]
      change [6,8,11,10]=(Q 35).take 4 at out34four
      exact out34four.symm
    · rw [h334,h344] at out34four
      rw [h334]
      change [6,8,11,10]=(Q 35).take 4 at out34four
      exact out34four.symm
  have p35five : (Q 35).take 5=[6,8,11,(14+c 33 4)%10+5,a 35 4] := by
    rw [take_succ_getD (Q 35) 4
      (Nat.lt_of_lt_of_le (by decide : 4<6) (hroom 35 (by decide))),p35four] <;> rfl
  have e34five := caps_window_partial_edge width rows hc b hb 34 (by decide) 5 (by decide) hw5
  change partialEdgeB 34 ((Q 34).take 5) ((Q 35).take 5) (c 34 5)=true at e34five
  rw [p34five,p35five] at e34five
  have g34five := partial_bounds _ _ _ _ e34five
  have out34five := stationary_output 34 _ _ _ (by decide) e34five
  have last34five := congrArg (fun P : List Nat => P.getD 4 0) out34five
  change (a 34 4+(14+c 33 4)/10)%10+
    (14+c 33 4+(a 34 4+c 34 5)/10)%10=a 35 4 at last34five
  have low34 : (14+c 33 4)/10=1 := by
    have bound := g33four.2
    omega
  rw [low34] at last34five
  have e35five := caps_window_partial_edge width rows hc b hb 35 (by decide) 5 (by decide) hw5
  change partialEdgeB 35 ((Q 35).take 5) ((Q 36).take 5) (c 35 5)=true at e35five
  rw [p35five] at e35five
  have g35five := partial_bounds _ _ _ _ e35five
  have out35five := stationary_output 35 _ _ _ (by decide) e35five
  have last35five := congrArg (fun P : List Nat => P.getD 4 0) out35five
  change (a 35 4+(((14+c 33 4)%10+5)+1)/10)%10+
    (a 35 4+c 35 5)%10=((Q 36).take 5).getD 4 0 at last35five
  have low35 : (((14+c 33 4)%10+5)+1)/10=1 := by
    rcases bit334 with hbit | hbit <;> rw [hbit] <;> decide
  have target36 : ((Q 36).take 5).getD 4 0=a 36 4 := by
    change ((Q 36).take 5).getD 4 0=(Q 36).getD 4 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 4<5)]
  rw [low35,target36,h365] at last35five

  have inverse35 := phase35_fifteen_inverse _ _
    (g35five.1 _ (by simp)) g35five.2 last35five
  have domainK : 14+c 33 4=14 ∨ 14+c 33 4=15 := by
    rcases bit334 with h | h
    · exact Or.inl (congrArg (fun x : Nat => 14+x) h)
    · exact Or.inr (congrArg (fun x : Nat => 14+x) h)
  have inverse34 := phase34_seven_sources _ _ _ _ domainK
    (g34five.1 _ (by simp)) g34five.2 inverse35.1 last34five
  have inverse33 := phase33_original_inverse _ _ _ _ lower33
    (g33five.1 _ (by simp)) g33five.2 g33four.2 step334 last33five inverse34.2
  have domain33 : a 33 4=10 ∨ a 33 4=15 := by
    rcases inverse33 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have inverse32 := phase32_original_inverse _ _ _
    (g32six.1 _ (by simp)) g32six.2 domain33 last32six
  have domain32 : a 32 5=3 ∨ a 32 5=8 ∨ a 32 5=12 ∨ a 32 5=17 := by
    rcases inverse32 with h | h
    · rcases h.2 with hX | hX
      · exact Or.inl hX
      · exact Or.inr (Or.inr (Or.inl hX))
    · rcases h.2 with hX | hX
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr (Or.inr hX))
  have inverse31 := phase31_original_inverse _ _ _
    g31six.2 zero315 domain32 last31six
  have high334 : c 33 4=1 := by
    rcases inverse33 with h | h
    · rw [h.1,h.2.1] at step334
      exact step334
    · rw [h.1,h.2.1] at step334
      exact step334
  rw [high334] at p34four p35four
  change (Q 34).take 4=[1,7,4,15] at p34four
  change (Q 35).take 4=[6,8,11,10] at p35four
  have tuples := paired_future_join _ _ _ _ _ _ _ _
    inverse31 inverse32 inverse33 ⟨inverse34.1,inverse35.2⟩
  exact ⟨p32five,p33four,p34four,p35four,tuples⟩

#print axioms caps_phase31_ten_nine_thirteen_phase36_fifteen_profile

end W20ScalarT240.Terminal31Phase36FifteenProfile
