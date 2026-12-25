import P196.W20ScalarT240.Terminal48C5Back
import P196.W20ScalarT240.Head45EarlierSeconds
import P196.W20ScalarT240.Head45FourEarlierSeconds

/-!
Original C5=[7,3,14,10,5] at48 forces two shared original43 six-prefixes.
All omitted-suffix carries belong to the same actual rows. Symbolic
coordinate arithmetic reuses existing C5 history without a row census.
Structural helpers are credited to Terminal43BTenCut, Head45EarlierSeconds,
Terminal48C5Back and JointPhysical. The generic head4 endpoint is separate.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48C5Earlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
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
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  rw [take_succ_getD Q 2 (by omega),take_succ_getD Q 1 (by omega),
    take_succ_getD Q 0 (by omega)] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem phase45_second (h a c : Nat)
    (hh : h=4 ∨ h=9) (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 45 [h,a] [9,11] c=true) :
    a=5 := by
  have hout := stationary_output 45 [h,a] [9,11] c (by decide) he
  have e0 := congrArg (fun Q : List Nat => Q.getD 0 0) hout
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have hbit : (a+c)/10≤1 := by omega
  rcases hh with rfl | rfl
  · change 5+(4+(a+c)/10)%10=9 at e0
    change a%10+(a+c)%10=11 at e1
    have hzero : (a+c)/10=0 := by omega
    omega
  · change (9+(a+c)/10)%10=9 at e0
    change (a+1)%10+(a+c)%10=11 at e1
    have hzero : (a+c)/10=0 := by omega
    omega

private theorem phase44_second_six_impossible (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z] [9,5] c=true) : False := by
  have hout := moving_output 44 [3,6,z] [9,5] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  change z%10+(6+(z+c)/10)%10=5 at e
  have hbit : (z+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (by omega : 6+(z+c)/10<10)] at e
  omega

private theorem phase44_third_bound (z x c v : Nat)
    (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,1,z,x] [4,5,v] c=true) :
    (z=4 ∨ z=13) ∧ v≤14 := by
  have hout := moving_output 44 [3,1,z,x] [4,5,v] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  change z%10+(1+(z+(x+c)/10)/10)%10=5 at e1
  change (x+z/10)%10+(z+(x+c)/10)%10=v at e2
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have b2 : (z+(x+c)/10)/10=0 ∨ (z+(x+c)/10)/10=1 := by omega
  have hz' : z=4 ∨ z=13 := by
    rcases b2 with h | h <;> rw [h] at e1 <;> omega
  refine ⟨hz',?_⟩
  have hlo : (x+z/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hz' with rfl | rfl <;> omega

private theorem phase45_third (z c v : Nat)
    (hz : z≤14) (hc : c≤1) (hv : v=5 ∨ v=14)
    (he : partialEdgeB 45 [4,5,z] [9,11,v] c=true) :
    z=12 ∧ c=1 ∧ v=5 := by
  have hout := stationary_output 45 [4,5,z] [9,11,v] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  change 5+(5+(z+c)/10)%10=11 at e1
  change z%10+(z+c)%10=v at e2
  have hbit : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by omega
  rcases hv with rfl | rfl
  · exact ⟨by omega,by omega,rfl⟩
  · omega

private theorem phase46_fourth_zero (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,11,5,x] [13,1,7,5] c=true) :
    x=0 := by
  have hout := stationary_output 46 [9,11,5,x] [13,1,7,5] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  change x%10+(5+(x+c)/10)%10=5 at e
  have hbit : (x+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (by omega : 5+(x+c)/10<10)] at e
  omega

private theorem phase45_fourth_nine (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 45 [4,5,12,x] [9,11,5,0] c=true) :
    x=9 ∧ c=1 := by
  have hout := stationary_output 45 [4,5,12,x] [9,11,5,0] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  change (x+1)%10+(x+c)%10=0 at e
  exact ⟨by omega,by omega⟩

private theorem phase42_third_lower (a z c v : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z] [11,10,v] c=true) :
    5≤v := by
  have hout := stationary_output 42 [4,a,z] [11,10,v] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  change a%10+(4+(a+(z+c)/10)/10)%10=10 at e1
  change (z+a/10)%10+(a+(z+c)/10)%10=v at e2
  have h2 : (z+c)/10≤1 := by omega
  have h1 : (a+(z+c)/10)/10≤1 := by omega
  have b1 : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
  have ha' : a=6 ∨ a=15 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  rcases ha' with rfl | rfl <;> omega

private theorem phase43_third_six (z c v : Nat)
    (hz : z≤18) (hzlo : 5≤z) (hc : c≤1) (hv : v=4 ∨ v=13)
    (he : partialEdgeB 43 [11,10,z] [3,1,v] c=true) :
    z=6 ∧ c=0 ∧ v=13 := by
  have hout := stationary_output 43 [11,10,z] [3,1,v] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  change 1+(10+(z+c)/10)%10=1 at e1
  change (z+1)%10+(z+c)%10=v at e2
  have hbit : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by omega
  rcases hv with rfl | rfl
  · omega
  · exact ⟨by omega,by omega,rfl⟩

private theorem phase44_fourth_choices (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,1,13,x] [4,5,12] c=true) :
    x=8 ∨ x=17 := by
  have hout := moving_output 44 [3,1,13,x] [4,5,12] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  change (x+1)%10+(13+(x+c)/10)%10=12 at e
  have b : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases b with h | h <;> rw [h] at e <;> omega

private theorem phase43_fourth_choices (x c X : Nat)
    (hx : x≤18) (hc : c≤1) (hX : X=8 ∨ X=17)
    (he : partialEdgeB 43 [11,10,6,x] [3,1,13,X] c=true) :
    (x=4 ∧ c=0 ∧ X=8) ∨ (x=8 ∧ c=1 ∧ X=17) := by
  have hout := stationary_output 43 [11,10,6,x] [3,1,13,X] c (by decide) he
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  change 7+(6+(x+c)/10)%10=13 at e2
  change x%10+(x+c)%10=X at e3
  have hbit : (x+c)/10≤1 := by omega
  have hzero : (x+c)/10=0 := by omega
  rcases hX with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase44_fifth_choices (x y c : Nat)
    (hx : x=8 ∨ x=17) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,1,13,x,y] [4,5,12,9] c=true) :
    y=1 ∨ y=10 := by
  have hout := moving_output 44 [3,1,13,x,y] [4,5,12,9] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  change (y+(x+1)/10)%10+(x+(y+c)/10)%10=9 at e
  have hbit : (y+c)/10≤1 := by omega
  have b : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases hx with rfl | rfl <;>
    rcases b with h | h <;> simp [h] at e <;> omega

private theorem phase43_fifth_choices (x y c X Y : Nat)
    (hx : x=4 ∨ x=8) (hy : y≤18) (hc : c≤1)
    (hX : X=8 ∨ X=17) (hY : Y=1 ∨ Y=10)
    (he : partialEdgeB 43 [11,10,6,x,y] [3,1,13,X,Y] c=true) :
    (x=4 ∧ y=0 ∧ c=1 ∧ X=8 ∧ Y=1) ∨
    (x=4 ∧ y=5 ∧ c=0 ∧ X=8 ∧ Y=10) ∨
    (x=8 ∧ y=10 ∧ c=1 ∧ X=17 ∧ Y=1) ∨
    (x=8 ∧ y=15 ∧ c=0 ∧ X=17 ∧ Y=10) := by
  have hout := stationary_output 43 [11,10,6,x,y] [3,1,13,X,Y] c (by decide) he
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  change x%10+(x+(y+c)/10)%10=X at e3
  change (y+x/10)%10+(y+c)%10=Y at e4
  have hbit : (y+c)/10≤1 := by omega
  rcases hx with rfl | rfl <;> rcases hX with rfl | rfl <;>
    rcases hY with rfl | rfl <;> simp at e3 e4 ⊢ <;> omega

private theorem coordinates42five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x,y] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 42 [4,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase42_fifth_lower (a z x y c v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x,y] [11,10,6,4,v] c=true) :
    3≤v := by
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42five a z x y c [11,10,6,4,v] he
  change 10=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 6=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 4=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change v=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have b4 : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have b1 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
      (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
  have ha' : a=6 ∨ a=15 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  have hz' : z=0 ∨ z=9 := by
    rcases ha' with rfl | rfl <;> rcases b2 with h | h <;>
      simp [h] at e2 <;> omega
  have hx' : x=4 ∨ x=13 := by
    rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases b3 with h | h <;> simp [h] at e3 <;> omega
  rcases hx' with rfl | rfl <;> rcases b4 with h | h <;>
    simp [h] at e4 <;> omega

private theorem phase45_fifth_choices (y c Y : Nat)
    (hy : y≤18) (hc : c≤1) (hY : Y=2 ∨ Y=11)
    (he : partialEdgeB 45 [4,5,12,9,y] [9,11,5,0,Y] c=true) :
    (y=10 ∧ c=1 ∧ Y=2) ∨ (y=15 ∧ c=0 ∧ Y=11) := by
  have hout := stationary_output 45 [4,5,12,9,y] [9,11,5,0,Y] c (by decide) he
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  change (9+(y+c)/10)%10=0 at e3
  change (y+1)%10+(y+c)%10=Y at e4
  have hbit : (y+c)/10≤1 := by omega
  have hone : (y+c)/10=1 := by omega
  rcases hY with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase44_next_fifth_bound (x y w c : Nat) (dst : List Nat)
    (hx : x=8 ∨ x=17) (hy : y=1 ∨ y=10)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,1,13,x,y,w] dst c=true) :
    dst.getD 4 0≤11 := by
  have hout := moving_output 44 [3,1,13,x,y,w] dst c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  change (w+(y+(x+1)/10)/10)%10+(y+(w+c)/10)%10=dst.getD 4 0 at e
  have hbit : (w+c)/10≤1 := by omega
  have hlo : (w+(y+(x+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hy with rfl | rfl <;> omega

private theorem phase44_sixth_choices (x y w c : Nat)
    (hx : x=8 ∨ x=17) (hy : y=1 ∨ y=10)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,1,13,x,y,w] [4,5,12,9,10] c=true) :
    (y=10 ∧ w=18) ∨ (y=1 ∧ ((w=9 ∧ c=0) ∨ w=18)) := by
  have hout := moving_output 44 [3,1,13,x,y,w] [4,5,12,9,10] c (by decide) he
  have e := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  change (w+(y+(x+1)/10)/10)%10+(y+(w+c)/10)%10=10 at e
  have hbit : (w+c)/10≤1 := by omega
  have b : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases b with h | h <;> simp [h] at e ⊢ <;> omega

private theorem phase43_A_sixth (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 43 [11,10,6,4,5,z] [3,1,13,8,10,18] c=true) :
    z=9 ∧ c=0 := by
  have hout := stationary_output 43 [11,10,6,4,5,z] [3,1,13,8,10,18] c (by decide) he
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  have e5 := congrArg (fun Q : List Nat => Q.getD 5 0) hout
  change 5+(5+(z+c)/10)%10=10 at e4
  change z%10+(z+c)%10=18 at e5
  have hbit : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by omega
  exact ⟨by omega,by omega⟩

private theorem phase43_C_sixth (z c W : Nat)
    (hz : z≤18) (hc : c≤1) (hW : W=9 ∨ W=18)
    (he : partialEdgeB 43 [11,10,6,8,10,z] [3,1,13,17,1,W] c=true) :
    z=14 ∨ z=18 := by
  have hout := stationary_output 43 [11,10,6,8,10,z] [3,1,13,17,1,W] c (by decide) he
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  have e5 := congrArg (fun Q : List Nat => Q.getD 5 0) hout
  change (10+(z+c)/10)%10=1 at e4
  change (z+1)%10+(z+c)%10=W at e5
  have hbit : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by omega
  rcases hW with rfl | rfl <;> omega

private theorem phase43_D_sixth (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 43 [11,10,6,8,15,z] [3,1,13,17,10,18] c=true) :
    z=8 ∧ c=1 := by
  have hout := stationary_output 43 [11,10,6,8,15,z] [3,1,13,17,10,18] c (by decide) he
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  have e5 := congrArg (fun Q : List Nat => Q.getD 5 0) hout
  change 5+(15+(z+c)/10)%10=10 at e4
  change (z+1)%10+(z+c)%10=18 at e5
  have hbit : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by omega
  exact ⟨by omega,by omega⟩

private theorem phase42_sixth_bound (a z x y w c v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x,y,w] [11,10,6,8,10,v] c=true) :
    v≤12 := by
  have hout := stationary_output 42 [4,a,z,x,y,w] [11,10,6,8,10,v] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  have e5 := congrArg (fun Q : List Nat => Q.getD 5 0) hout
  change a%10+(4+(a+(z+(x+(y+(w+c)/10)/10)/10)/10)/10)%10=10 at e1
  change (z+a/10)%10+(a+(z+(x+(y+(w+c)/10)/10)/10)/10)%10=6 at e2
  change (x+(z+a/10)/10)%10+(z+(x+(y+(w+c)/10)/10)/10)%10=8 at e3
  change (y+(x+(z+a/10)/10)/10)%10+(x+(y+(w+c)/10)/10)%10=10 at e4
  change (w+(y+(x+(z+a/10)/10)/10)/10)%10+(y+(w+c)/10)%10=v at e5
  have h5 : (w+c)/10≤1 := by omega
  have h4 : (y+(w+c)/10)/10≤1 := by omega
  have h3 : (x+(y+(w+c)/10)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+(w+c)/10)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+(w+c)/10)/10)/10)/10)/10≤1 := by omega
  have b4 : (y+(w+c)/10)/10=0 ∨ (y+(w+c)/10)/10=1 := by omega
  have b3 : (x+(y+(w+c)/10)/10)/10=0 ∨
      (x+(y+(w+c)/10)/10)/10=1 := by omega
  have b2 : (z+(x+(y+(w+c)/10)/10)/10)/10=0 ∨
      (z+(x+(y+(w+c)/10)/10)/10)/10=1 := by omega
  have b1 : (a+(z+(x+(y+(w+c)/10)/10)/10)/10)/10=0 ∨
      (a+(z+(x+(y+(w+c)/10)/10)/10)/10)/10=1 := by omega
  have ha' : a=6 ∨ a=15 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  have hz' : z=0 ∨ z=9 := by
    rcases ha' with rfl | rfl <;> rcases b2 with h | h <;>
      simp [h] at e2 <;> omega
  have hx' : x=8 ∨ x=17 := by
    rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases b3 with h | h <;> simp [h] at e3 <;> omega
  have hy' : y=2 ∨ y=11 := by
    rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases hx' with rfl | rfl <;> rcases b4 with h | h <;>
      simp [h] at e4 <;> omega
  have hlo : (w+(y+(x+(z+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  rcases hy' with rfl | rfl <;> omega

/-- Necessary shared43..46 history for the actual original C5 row.
The two alternatives retain the SAME actual43 sixth coefficient and carry. -/
theorem caps_phase48_c_five_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,3,14,10,5]) :
    let Q (s : Nat) := rows.getD (b+s) []
    6≤width ∧ (Q 45).take 5=[4,5,12,9,10] ∧
      highCarry (b+45) (Q 45) 5=1 ∧
      (Q 46).take 5=[9,11,5,0,2] ∧
      (((Q 43).take 6=[11,10,6,4,5,9] ∧
        highCarry (b+43) (Q 43) 6=0 ∧
        (Q 44).take 6=[3,1,13,8,10,18]) ∨
       ((Q 43).take 6=[11,10,6,8,15,8] ∧
        highCarry (b+43) (Q 43) 6=1 ∧
        (Q 44).take 6=[3,1,13,17,10,18])) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  obtain ⟨hw6,h47,hc47,ha46,hz46,hx46,hy46,hv47⟩ :=
    Terminal48C5Back.caps_phase48_c_five_history width rows hc b hb h48
  change (Q 47).take 5=[13,1,7,5,2] at h47
  change a 46 1=11 at ha46
  change a 46 2=5 ∨ a 46 2=14 at hz46
  change a 46 4=2 ∨ a 46 4=11 at hy46
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p2 (s : Nat) (hs : s≤48) :
      (Q s).take 2=[a s 0,a s 1] :=
    two_prefix (Q s) (by have := hlen s hs; omega)
  have p3 (s : Nat) (hs : s≤48) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have p4 (s : Nat) (hs : s≤48) :
      (Q s).take 4=[a s 0,a s 1,a s 2,a s 3] :=
    four_prefix (Q s) (by have := hlen s hs; omega)
  have p5 (s : Nat) (hs : s≤48) :
      (Q s).take 5=[a s 0,a s 1,a s 2,a s 3,a s 4] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  have p6 (s : Nat) (hs : s≤48) :
      (Q s).take 6=[a s 0,a s 1,a s 2,a s 3,a s 4,a s 5] :=
    six_prefix (Q s) (by have := hlen s hs; omega)
  have edge (s : Nat) (hs : s≤47) (k : Nat) (hk0 : 0<k) (hk6 : k≤6) :
      partialEdgeB s ((Q s).take k) ((Q (s+1)).take (k-advance s)) (c s k)=true :=
    caps_window_partial_edge width rows hc b hb s (by omega) k hk0 (by omega)
  have inlet (s : Nat) (hs : s≤47) (k : Nat) (hk0 : 0<k) (hk6 : k≤6) :
      c s k≤1 :=
    (partial_bounds s _ _ _ (edge s hs k hk0 hk6)).2
  have val (s : Nat) (hs : s≤47) (j : Nat) (hj : j<6) : a s j≤18 := by
    have ee := edge s hs 6 (by decide) (by decide)
    rw [p6 s (by omega)] at ee
    have gg := (partial_bounds s _ _ _ ee).1
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact gg _ (by simp)
  have heads : a 42 0=4 ∧ a 43 0=11 ∧ a 44 0=3 ∧ a 46 0=9 := by
    have h42 := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have h43 := caps_head_bulk_except45 width rows hc (b+43) (by omega) (by omega)
    have h44 := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have h46 := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
    have ports :
        (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
        (leftRow (b+43)).getD (cut (b+43)%20) 0=11 ∧
        (leftRow (b+44)).getD (cut (b+44)%20) 0=3 ∧
        (leftRow (b+46)).getD (cut (b+46)%20) 0=9 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h42.trans ports.1,h43.trans ports.2.1,
      h44.trans ports.2.2.1,h46.trans ports.2.2.2⟩
  have hheads45 : a 45 0=4 ∨ a 45 0=9 := by
    have hh := caps_head_domain width rows hc (b+45) (by omega)
    have hm : (b+45)%80=45 := by omega
    simpa [headDigit,headDomain,hm,Q,a] using hh
  have e45two := edge 45 (by decide) 2 (by decide) (by decide)
  change partialEdgeB 45 ((Q 45).take 2) ((Q 46).take 2) (c 45 2)=true at e45two
  rw [p2 45 (by decide),p2 46 (by decide),heads.2.2.2,ha46] at e45two
  have ha45 : a 45 1=5 :=
    phase45_second (a 45 0) (a 45 1) (c 45 2) hheads45
      (val 45 (by decide) 1 (by decide)) (inlet 45 (by decide) 2 (by decide) (by decide)) e45two
  have hhead45 : a 45 0=4 := by
    rcases hheads45 with hfour | hnine
    · exact hfour
    · have hh := Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
        width rows hc b hb hnine
      have ha44 : a 44 1=6 := hh.2.1
      have ee := edge 44 (by decide) 3 (by decide) (by decide)
      change partialEdgeB 44 ((Q 44).take 3) ((Q 45).take 2) (c 44 3)=true at ee
      rw [p3 44 (by decide),p2 45 (by decide),heads.2.2.1,ha44,hnine,ha45] at ee
      exact False.elim (phase44_second_six_impossible (a 44 2) (c 44 3)
        (val 44 (by decide) 2 (by decide)) (inlet 44 (by decide) 3 (by decide) (by decide)) ee)
  obtain ⟨ha43,ha44,hc43two⟩ :=
    Head45FourEarlierSeconds.caps_head45_four_earlier_seconds width rows hc b hb hhead45
  change a 43 1=10 at ha43
  change a 44 1=1 at ha44
  have e44four := edge 44 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 44 ((Q 44).take 4) ((Q 45).take 3) (c 44 4)=true at e44four
  rw [p4 44 (by decide),p3 45 (by decide),heads.2.2.1,ha44,hhead45,ha45] at e44four
  obtain ⟨hz44,hz45bound⟩ := phase44_third_bound
    (a 44 2) (a 44 3) (c 44 4) (a 45 2)
    (val 44 (by decide) 2 (by decide)) (val 44 (by decide) 3 (by decide))
    (inlet 44 (by decide) 4 (by decide) (by decide)) e44four
  have e45three := edge 45 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 45 ((Q 45).take 3) ((Q 46).take 3) (c 45 3)=true at e45three
  rw [p3 45 (by decide),p3 46 (by decide),hhead45,ha45,heads.2.2.2,ha46] at e45three
  obtain ⟨hz45,hc45three,hz46five⟩ := phase45_third (a 45 2) (c 45 3) (a 46 2)
    hz45bound (inlet 45 (by decide) 3 (by decide) (by decide)) hz46 e45three
  have h47four : (Q 47).take 4=[13,1,7,5] := by
    have hh := congrArg (fun P : List Nat => P.take 4) h47
    simpa using hh
  have e46four := edge 46 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 46 ((Q 46).take 4) ((Q 47).take 4) (c 46 4)=true at e46four
  rw [p4 46 (by decide),heads.2.2.2,ha46,hz46five,h47four] at e46four
  have hx46zero := phase46_fourth_zero (a 46 3) (c 46 4)
    (val 46 (by decide) 3 (by decide)) (inlet 46 (by decide) 4 (by decide) (by decide)) e46four
  have e45four := edge 45 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) (c 45 4)=true at e45four
  rw [p4 45 (by decide),p4 46 (by decide),hhead45,ha45,hz45,
    heads.2.2.2,ha46,hz46five,hx46zero] at e45four
  obtain ⟨hx45,hc45four⟩ := phase45_fourth_nine (a 45 3) (c 45 4)
    (val 45 (by decide) 3 (by decide)) (inlet 45 (by decide) 4 (by decide) (by decide)) e45four
  have e42three := edge 42 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 3) ((Q 43).take 3) (c 42 3)=true at e42three
  rw [p3 42 (by decide),p3 43 (by decide),heads.1,heads.2.1,ha43] at e42three
  have hz43bound := phase42_third_lower (a 42 1) (a 42 2) (c 42 3) (a 43 2)
    (val 42 (by decide) 1 (by decide)) (val 42 (by decide) 2 (by decide))
    (inlet 42 (by decide) 3 (by decide) (by decide)) e42three
  have e43three := edge 43 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 43 ((Q 43).take 3) ((Q 44).take 3) (c 43 3)=true at e43three
  rw [p3 43 (by decide),p3 44 (by decide),heads.2.1,ha43,heads.2.2.1,ha44] at e43three
  obtain ⟨hz43,hc43three,hz44thirteen⟩ := phase43_third_six (a 43 2) (c 43 3) (a 44 2)
    (val 43 (by decide) 2 (by decide)) hz43bound
    (inlet 43 (by decide) 3 (by decide) (by decide)) hz44 e43three
  rw [hz44thirteen,hz45] at e44four
  have hx44 := phase44_fourth_choices (a 44 3) (c 44 4)
    (val 44 (by decide) 3 (by decide)) (inlet 44 (by decide) 4 (by decide) (by decide)) e44four
  have e43four := edge 43 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 43 ((Q 43).take 4) ((Q 44).take 4) (c 43 4)=true at e43four
  rw [p4 43 (by decide),p4 44 (by decide),heads.2.1,ha43,hz43,
    heads.2.2.1,ha44,hz44thirteen] at e43four
  have hx43data := phase43_fourth_choices (a 43 3) (c 43 4) (a 44 3)
    (val 43 (by decide) 3 (by decide)) (inlet 43 (by decide) 4 (by decide) (by decide)) hx44 e43four
  have hx43 : a 43 3=4 ∨ a 43 3=8 := by
    rcases hx43data with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  have e44five := edge 44 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44five
  rw [p5 44 (by decide),p4 45 (by decide),heads.2.2.1,ha44,hz44thirteen,
    hhead45,ha45,hz45,hx45] at e44five
  have hy44 := phase44_fifth_choices (a 44 3) (a 44 4) (c 44 5) hx44
    (val 44 (by decide) 4 (by decide)) (inlet 44 (by decide) 5 (by decide) (by decide)) e44five
  have e43five := edge 43 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true at e43five
  rw [p5 43 (by decide),p5 44 (by decide),heads.2.1,ha43,hz43,
    heads.2.2.1,ha44,hz44thirteen] at e43five
  have hcases43 := phase43_fifth_choices (a 43 3) (a 43 4) (c 43 5) (a 44 3) (a 44 4)
    hx43 (val 43 (by decide) 4 (by decide))
    (inlet 43 (by decide) 5 (by decide) (by decide)) hx44 hy44 e43five
  have e45five := edge 45 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 45 ((Q 45).take 5) ((Q 46).take 5) (c 45 5)=true at e45five
  rw [p5 45 (by decide),p5 46 (by decide),hhead45,ha45,hz45,hx45,
    heads.2.2.2,ha46,hz46five,hx46zero] at e45five
  have hlast45 := phase45_fifth_choices (a 45 4) (c 45 5) (a 46 4)
    (val 45 (by decide) 4 (by decide)) (inlet 45 (by decide) 5 (by decide) (by decide))
    hy46 e45five
  have e44six := edge 44 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true at e44six
  rw [p6 44 (by decide),p5 45 (by decide),heads.2.2.1,ha44,hz44thirteen,
    hhead45,ha45,hz45,hx45] at e44six
  have hy45bound := phase44_next_fifth_bound (a 44 3) (a 44 4) (a 44 5) (c 44 6)
    [4,5,12,9,a 45 4] hx44 hy44 (val 44 (by decide) 5 (by decide))
    (inlet 44 (by decide) 6 (by decide) (by decide)) e44six
  change a 45 4≤11 at hy45bound
  have hlast : a 45 4=10 ∧ c 45 5=1 ∧ a 46 4=2 := by
    rcases hlast45 with hh | hh
    · exact hh
    · omega
  obtain ⟨hy45,hc45five,hy46two⟩ := hlast
  rw [hy45] at e44six
  have hsix44 := phase44_sixth_choices (a 44 3) (a 44 4) (a 44 5) (c 44 6)
    hx44 hy44 (val 44 (by decide) 5 (by decide))
    (inlet 44 (by decide) 6 (by decide) (by decide)) e44six
  have p45five : (Q 45).take 5=[4,5,12,9,10] := by
    rw [p5 45 (by decide),hhead45,ha45,hz45,hx45,hy45]
  have p46five : (Q 46).take 5=[9,11,5,0,2] := by
    rw [p5 46 (by decide),heads.2.2.2,ha46,hz46five,hx46zero,hy46two]
  have e42five := edge 42 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42five
  rw [p5 42 (by decide),p5 43 (by decide),heads.1,heads.2.1,ha43,hz43] at e42five
  have e42six := edge 42 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true at e42six
  rw [p6 42 (by decide),p6 43 (by decide),heads.1,heads.2.1,ha43,hz43] at e42six
  have e43six := edge 43 (by decide) 6 (by decide) (by decide)
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true at e43six
  rw [p6 43 (by decide),p6 44 (by decide),heads.2.1,ha43,hz43,
    heads.2.2.1,ha44,hz44thirteen] at e43six
  refine ⟨hw6,p45five,hc45five,p46five,?_⟩
  rcases hcases43 with ⟨hx,hy,hc5,hX,hY⟩ | ⟨hx,hy,hc5,hX,hY⟩ |
    ⟨hx,hy,hc5,hX,hY⟩ | ⟨hx,hy,hc5,hX,hY⟩
  · exfalso
    rw [hx,hy] at e42five
    have bad := phase42_fifth_lower (a 42 1) (a 42 2) (a 42 3) (a 42 4) (c 42 5) 0
      (val 42 (by decide) 1 (by decide)) (val 42 (by decide) 2 (by decide))
      (val 42 (by decide) 3 (by decide)) (val 42 (by decide) 4 (by decide))
      (inlet 42 (by decide) 5 (by decide) (by decide)) e42five
    omega
  · have hw44 : a 44 5=18 := by omega
    rw [hx,hy,hX,hY,hw44] at e43six
    obtain ⟨hw43,hc43six⟩ := phase43_A_sixth (a 43 5) (c 43 6)
      (val 43 (by decide) 5 (by decide)) (inlet 43 (by decide) 6 (by decide) (by decide)) e43six
    apply Or.inl
    refine ⟨?_,hc43six,?_⟩
    · rw [p6 43 (by decide),heads.2.1,ha43,hz43,hx,hy,hw43]
    · rw [p6 44 (by decide),heads.2.2.1,ha44,hz44thirteen,hX,hY,hw44]
  · exfalso
    have hw44 : a 44 5=9 ∨ a 44 5=18 := by omega
    rw [hx,hy,hX,hY] at e43six
    have high43 := phase43_C_sixth (a 43 5) (c 43 6) (a 44 5)
      (val 43 (by decide) 5 (by decide)) (inlet 43 (by decide) 6 (by decide) (by decide))
      hw44 e43six
    rw [hx,hy] at e42six
    have low43 := phase42_sixth_bound (a 42 1) (a 42 2) (a 42 3) (a 42 4) (a 42 5)
      (c 42 6) (a 43 5)
      (val 42 (by decide) 1 (by decide)) (val 42 (by decide) 2 (by decide))
      (val 42 (by decide) 3 (by decide)) (val 42 (by decide) 4 (by decide))
      (val 42 (by decide) 5 (by decide)) (inlet 42 (by decide) 6 (by decide) (by decide)) e42six
    omega
  · have hw44 : a 44 5=18 := by omega
    rw [hx,hy,hX,hY,hw44] at e43six
    obtain ⟨hw43,hc43six⟩ := phase43_D_sixth (a 43 5) (c 43 6)
      (val 43 (by decide) 5 (by decide)) (inlet 43 (by decide) 6 (by decide) (by decide)) e43six
    apply Or.inr
    refine ⟨?_,hc43six,?_⟩
    · rw [p6 43 (by decide),heads.2.1,ha43,hz43,hx,hy,hw43]
    · rw [p6 44 (by decide),heads.2.2.1,ha44,hz44thirteen,hX,hY,hw44]

/-- The two retained43 sixth coefficients are incompatible with the
actual scalar tail at width6, independently at each original offset. -/
theorem caps_phase48_c_five_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,3,14,10,5]) :
    7≤width := by
  obtain ⟨hw6,_,_,_,hcases⟩ :=
    caps_phase48_c_five_earlier_history width rows hc b hb h48
  by_cases h : 7≤width
  · exact h
  · have hw : width=6 := by omega
    have ht := caps_scalar_tail width rows hc (b+43) (by omega)
    rw [hw] at ht
    change (rows.getD (b+43) []).getD 5 0=scalar (b+43) at ht
    have hs : scalar (b+43)=16 ∨ scalar (b+43)=10 ∨ scalar (b+43)=4 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have hv : (rows.getD (b+43) []).getD 5 0=9 ∨
        (rows.getD (b+43) []).getD 5 0=8 := by
      rcases hcases with hh | hh
      · have hp := congrArg (fun P : List Nat => P.getD 5 0) hh.1
        exact Or.inl (by simpa only [getD_take_lt _ 6 5 (by decide)] using hp)
      · have hp := congrArg (fun P : List Nat => P.getD 5 0) hh.1
        exact Or.inr (by simpa only [getD_take_lt _ 6 5 (by decide)] using hp)
    omega

#print axioms caps_phase48_c_five_earlier_history
#print axioms caps_phase48_c_five_width_seven
end W20ScalarT240.Terminal48C5Earlier
