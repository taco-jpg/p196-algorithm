import P196.W20ScalarT240.Terminal40ZeroThird
import P196.W20ScalarT240.Terminal42EightSixCut
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-!
Shared original38..43 history for the B1/B2 four-prefix [11,12,14,10].
All suffix carries belong to the same actual rows. Original40 uses its
moving crop. The two B fifths9/11 are incompatible with the retained history.
No finite census, constructor, scalar-period assumption, or new tail
induction is used. Structural helpers and coordinate projections are
credited copies/extensions of Terminal40ZeroThird, Terminal42EightSixCut,
Terminal48B14EarlierProfile and JointPhysical.
SOURCE ONLY: compilation, official same-object replay and axiom audit pending.
Separate from fixed23, fixed31 and the post31 fixed6 cohort.
-/
namespace W20ScalarT240.Terminal43BTenCut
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

private theorem coordinates42 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have h := stationary_output 42 [4,a,z,x] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase42_shape (a z x c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x] [11,12,14,10] c=true) :
    (a=8 ∨ a=17) ∧ (z=6 ∨ z=15) := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  have b2 : (z+(x+c)/10)/10=0 ∨ (z+(x+c)/10)/10=1 := by omega
  have b1 : (a+(z+(x+c)/10)/10)/10=0 ∨
      (a+(z+(x+c)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,_⟩ := coordinates42 a z x c [11,12,14,10] he
  change 12=a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 at e1
  change 14=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 at e2
  have ha' : a=8 ∨ a=17 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  refine ⟨ha',?_⟩
  rcases ha' with rfl | rfl <;>
    rcases b2 with h | h <;> rw [h] at e2 <;> omega

private theorem phase42_fourth (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,15,x] [11,12,14,10] c=true) :
    x=4 ∨ x=13 := by
  have hbit : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have e := (coordinates42 8 15 x c [11,12,14,10] he).2.2
  change 10=(x+1)%10+(15+(x+c)/10)%10 at e
  rcases hbit with h | h <;> simp [h] at e <;> omega

private theorem coordinates41 (a z c : Nat) (dst : List Nat)
    (he : partialEdgeB 41 [2,a,z] dst c=true) :
    dst.getD 0 0=2+(2+(a+(z+c)/10)/10)%10 ∧
    dst.getD 1 0=a%10+(a+(z+c)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(z+c)%10 := by
  have h := stationary_output 41 [2,a,z] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase41_shape (a z c A Z : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hA : A=8 ∨ A=17) (hZ : Z=6 ∨ Z=15)
    (he : partialEdgeB 41 [2,a,z] [4,A,Z] c=true) :
    (A=8 ∧ a=4 ∧
      ((Z=6 ∧ z=3 ∧ c=0) ∨ (Z=15 ∧ z=7 ∧ c=1))) ∨
    (A=17 ∧ a=8 ∧
      ((Z=6 ∧ z=13 ∧ c=0) ∨ (Z=15 ∧ z=17 ∧ c=1))) := by
  have h2 : (z+c)/10≤1 := by omega
  have h1 : (a+(z+c)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2⟩ := coordinates41 a z c [4,A,Z] he
  change 4=2+(2+(a+(z+c)/10)/10)%10 at e0
  change A=a%10+(a+(z+c)/10)%10 at e1
  change Z=(z+a/10)%10+(z+c)%10 at e2
  rw [Nat.mod_eq_of_lt (by omega : 2+(a+(z+c)/10)/10<10)] at e0
  have h10 : (a+(z+c)/10)/10=0 := by omega
  have hasum : a+(z+c)/10<10 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9,Nat.mod_eq_of_lt hasum] at e1
  rcases hA with hA8 | hA17
  · have ha4 : a=4 := by omega
    have h20 : (z+c)/10=0 := by omega
    have hzsum : z+c<10 := by omega
    rw [ha4] at e2
    change Z=z%10+(z+c)%10 at e2
    rw [Nat.mod_eq_of_lt (by omega : z<10),Nat.mod_eq_of_lt hzsum] at e2
    refine Or.inl ⟨hA8,ha4,?_⟩
    rcases hZ with h6 | h15
    · exact Or.inl ⟨h6,by omega,by omega⟩
    · exact Or.inr ⟨h15,by omega,by omega⟩
  · have ha8 : a=8 := by omega
    have h21 : (z+c)/10=1 := by omega
    have hz9 : 9≤z := by omega
    rw [ha8] at e2
    change Z=z%10+(z+c)%10 at e2
    have hz10 : 10≤z := by
      by_contra hn
      have hz' : z=9 := by omega
      have hc' : c=1 := by omega
      rw [hz',hc'] at e2
      rcases hZ with h | h <;> omega
    have hlin : Z+20=2*z+c := by omega
    refine Or.inr ⟨hA17,ha8,?_⟩
    rcases hZ with h6 | h15
    · exact Or.inl ⟨h6,by omega,by omega⟩
    · exact Or.inr ⟨h15,by omega,by omega⟩

private theorem coordinates40 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,a,z,x] dst c=true) :
    dst.getD 0 0=a%10+(2+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have h := moving_output 40 [2,a,z,x] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase40_head_zero (a z x c A Z : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z,x] [2,A,Z] c=true) :
    a=0 := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  have e := (coordinates40 a z x c [2,A,Z] he).1
  change 2=a%10+(2+(a+(z+(x+c)/10)/10)/10)%10 at e
  rw [Nat.mod_eq_of_lt (by omega : 2+(a+(z+(x+c)/10)/10)/10<10)] at e
  have h10 : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at e
  omega

private theorem phase40_small_second (z x c A Z : Nat)
    (hz : z≤7) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,z,x] [2,A,Z] c=true) :
    A=z := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10=0 := by omega
  have e := (coordinates40 0 z x c [2,A,Z] he).2.1
  change A=z%10+((z+(x+c)/10)/10)%10 at e
  rw [h2,Nat.mod_eq_of_lt (by omega : z<10)] at e
  simpa only [Nat.zero_mod,Nat.add_zero] using e

private theorem phase41_fourth (x c X : Nat)
    (hx : x≤18) (hc : c≤1) (hX : X=4 ∨ X=13)
    (hin : (x+c)/10=1)
    (he : partialEdgeB 41 [2,4,7,x] [4,8,15,X] c=true) :
    (X=4 ∧ x=12 ∧ c=0) ∨ (X=13 ∧ x=16 ∧ c=1) := by
  have h := stationary_output 41 [2,4,7,x] [4,8,15,X] c (by decide) he
  have e := congrArg (fun P : List Nat => P.getD 3 0) h
  change x%10+(x+c)%10=X at e
  have hx10 : 10≤x := by
    by_contra hn
    have hx9 : x=9 := by omega
    have hc1 : c=1 := by omega
    rw [hx9,hc1] at e
    rcases hX with h | h <;> omega
  have hlin : X+20=2*x+c := by omega
  rcases hX with h4 | h13
  · exact Or.inl ⟨h4,by omega,by omega⟩
  · exact Or.inr ⟨h13,by omega,by omega⟩

private theorem coordinates40_five (x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,0,4,x,y] dst c=true) :
    dst.getD 2 0=x%10+(4+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(y+x/10)%10+(x+(y+c)/10)%10 := by
  have h := moving_output 40 [2,0,4,x,y] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl⟩

private theorem phase40_fourth_bound (x y c X : Nat)
    (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,4,x,y] [2,4,7,X] c=true) :
    X≤13 ∧ (x=3 ∨ x=12) := by
  have hn : (y+c)/10≤1 := by omega
  have hm : (x+(y+c)/10)/10≤1 := by omega
  obtain ⟨e2,e3⟩ := coordinates40_five x y c [2,4,7,X] he
  change 7=x%10+(4+(x+(y+c)/10)/10)%10 at e2
  change X=(y+x/10)%10+(x+(y+c)/10)%10 at e3
  rw [Nat.mod_eq_of_lt (by omega : 4+(x+(y+c)/10)/10<10)] at e2
  have hxshape : x=3 ∨ x=12 := by
    have hbit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbit with h | h <;> rw [h] at e2 <;> omega
  refine ⟨?_,hxshape⟩
  have hlow : (y+x/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhigh : (x+(y+c)/10)%10≤4 := by
    rcases hxshape with rfl | rfl <;> omega
  omega

private theorem phase40_fifth_shape (x y c : Nat)
    (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,4,x,y] [2,4,7,12] c=true) :
    ((x=3 ∧ (y=9 ∨ y=18)) ∨ (x=12 ∧ y=18)) ∧
      (y=9 → c=0) := by
  have hn : (y+c)/10≤1 := by omega
  have hb : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have shape := (phase40_fourth_bound x y c 12 hx hy hc he).2
  have e := (coordinates40_five x y c [2,4,7,12] he).2
  change 12=(y+x/10)%10+(x+(y+c)/10)%10 at e
  have result : (x=3 ∧ (y=9 ∨ y=18)) ∨ (x=12 ∧ y=18) := by
    rcases shape with hx3 | hx12
    · left
      refine ⟨hx3,?_⟩
      rw [hx3] at e
      rcases hb with h | h <;> simp [h] at e <;> omega
    · right
      refine ⟨hx12,?_⟩
      rw [hx12] at e
      rcases hb with h | h <;> simp [h] at e <;> omega
  refine ⟨result,?_⟩
  intro hy9
  have hx3 : x=3 := by rcases result with h | h <;> omega
  rw [hx3,hy9] at e
  have cb : c=0 ∨ c=1 := by omega
  rcases cb with h | h
  · exact h
  · rw [h] at e
    omega

private theorem positive_clock_zero_linear (z c v : Nat)
    (hz : z≤18) (hc : c≤1) (hin : (z+c)/10=1)
    (hv : 0<v) (he : v=(z+1)%10+(z+c)%10) :
    v+19=2*z+c := by
  have hz10 : 10≤z := by
    by_contra hn
    have hz9 : z=9 := by omega
    have hc1 : c=1 := by omega
    rw [hz9,hc1] at he
    omega
  omega

private theorem coordinates39_five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 39 [10,a,z,x,y] dst c=true) :
    dst.getD 1 0=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have h := stationary_output 39 [10,a,z,x,y] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase39_bad_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 39 [10,a,z,x,y] [2,0,4,12,18] c=true) :
    a=9 ∧ z=11 ∧ x=15 ∧ y=18 ∧ c=1 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ :=
    coordinates39_five a z x y c [2,0,4,12,18] he
  change 0=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 4=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 12=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 18=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
  have ha9 : a=9 := by omega
  rw [ha9] at e1 e2 e3 e4
  have h21 : (z+(x+(y+c)/10)/10)/10=1 := by omega
  change 4=(z+1)%10+(z+(x+(y+c)/10)/10)%10 at e2
  have lin2 := positive_clock_zero_linear z ((x+(y+c)/10)/10) 4
    hz h3 h21 (by decide) e2
  have hz11 : z=11 := by omega
  have h31 : (x+(y+c)/10)/10=1 := by omega
  rw [hz11] at e3 e4
  change 12=(x+1)%10+(x+(y+c)/10)%10 at e3
  have lin3 := positive_clock_zero_linear x ((y+c)/10) 12
    hx h4 h31 (by decide) e3
  have hx15 : x=15 := by omega
  have h41 : (y+c)/10=1 := by omega
  rw [hx15] at e4
  change 18=(y+1)%10+(y+c)%10 at e4
  have lin4 := positive_clock_zero_linear y c 18
    hy hc h41 (by decide) e4
  exact ⟨ha9,hz11,hx15,by omega,by omega⟩

private theorem coordinates38_five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 38 [6,a,z,x,y] dst c=true) :
    dst.getD 1 0=a%10+(6+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have h := stationary_output 38 [6,a,z,x,y] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase38_fifth_bound (a z x y c w : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,a,z,x,y] [10,9,11,15,w] c=true) :
    w≤17 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have b1 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
      (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ :=
    coordinates38_five a z x y c [10,9,11,15,w] he
  change 9=a%10+(6+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 11=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 15=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change w=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ashape : a=3 ∨ a=12 := by
    rcases b1 with h | h <;> simp [h] at e1 <;> omega
  have zshape : z=8 ∨ z=17 := by
    rcases ashape with rfl | rfl <;>
      rcases b2 with h | h <;> simp [h] at e2 <;> omega
  have xshape : x=7 ∨ x=16 := by
    rcases ashape with rfl | rfl <;>
      rcases zshape with rfl | rfl <;>
      rcases b3 with h | h <;> simp [h] at e3 <;> omega
  have hlow : (y+(x+(z+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhigh : (x+(y+c)/10)%10≤8 := by
    rcases xshape with rfl | rfl <;> omega
  omega

private theorem phase42_fifth_coordinate (s c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,8,15,4,s] dst c=true) :
    dst.getD 4 0=s%10+(4+(s+c)/10)%10 := by
  have h := stationary_output 42 [4,8,15,4,s] dst c (by decide) he
  rw [←h] <;> rfl

private theorem phase41_fifth_coordinate (v c : Nat) (dst : List Nat)
    (he : partialEdgeB 41 [2,4,7,12,v] dst c=true) :
    dst.getD 4 0=(v+1)%10+(v+c)%10 := by
  have h := stationary_output 41 [2,4,7,12,v] dst c (by decide) he
  rw [←h] <;> rfl

private theorem b_fifth_forces_small41 (v c s d w : Nat)
    (hv : v≤18) (hc : c≤1) (hs : s≤18) (hd : d≤1)
    (hin : (v+c)/10=0)
    (h41 : s=(v+1)%10+(v+c)%10)
    (h42 : w=s%10+(4+(s+d)/10)%10)
    (hw : w=9 ∨ w=11) : v≤7 := by
  by_contra hn
  have vc : v=8 ∨ v=9 := by omega
  have cb : c=0 ∨ c=1 := by omega
  have db : d=0 ∨ d=1 := by omega
  rcases vc with rfl | rfl <;>
    rcases cb with rfl | rfl <;>
    rcases db with rfl | rfl
  all_goals simp at hin h41
  all_goals subst s
  all_goals simp at h42
  all_goals omega

private theorem phase40_sixth_coordinate (y v c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,0,4,3,y,v] dst c=true) :
    dst.getD 4 0=(v+y/10)%10+(y+(v+c)/10)%10 := by
  have h := moving_output 40 [2,0,4,3,y,v] dst c (by decide) he
  rw [←h] <;> rfl

private theorem b_history_forces_large41 (y v c : Nat) (dst : List Nat)
    (hv : v≤18) (hc : c≤1) (hy : y=9 ∨ y=18)
    (hy9 : y=9 → (v+c)/10=0)
    (he : partialEdgeB 40 [2,0,4,3,y,v] dst c=true) :
    8≤dst.getD 4 0 := by
  have h := phase40_sixth_coordinate y v c dst he
  have hb : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hy with hy9' | hy18
  · have hz := hy9 hy9'
    rw [hy9',hz] at h
    change dst.getD 4 0=v%10+9 at h
    omega
  · rw [hy18] at h
    rcases hb with hh | hh <;> simp [hh] at h <;> omega

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+38) []).getD 0 0=6 ∧
    (rows.getD (b+39) []).getD 0 0=10 ∧
    (rows.getD (b+40) []).getD 0 0=2 ∧
    (rows.getD (b+41) []).getD 0 0=2 ∧
    (rows.getD (b+42) []).getD 0 0=4 := by
  have h (j : Nat) (hj0 : 38≤j) (hj1 : j≤42) :
      (rows.getD (b+j) []).getD 0 0=
        (leftRow (b+j)).getD (cut (b+j)%20) 0 := by
    have hh := caps_head_eq_bulk_outside_exceptions width rows hc (b+j)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hh
  have ports :
      (leftRow (b+38)).getD (cut (b+38)%20) 0=6 ∧
      (leftRow (b+39)).getD (cut (b+39)%20) 0=10 ∧
      (leftRow (b+40)).getD (cut (b+40)%20) 0=2 ∧
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  exact ⟨(h 38 (by decide) (by decide)).trans ports.1,
    (h 39 (by decide) (by decide)).trans ports.2.1,
    (h 40 (by decide) (by decide)).trans ports.2.2.1,
    (h 41 (by decide) (by decide)).trans ports.2.2.2.1,
    (h 42 (by decide) (by decide)).trans ports.2.2.2.2⟩

private theorem caps_phase40_bad_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+40) []).take 5≠[2,0,4,12,18] := by
  intro bad40
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j : Nat) := highCarry (b+j) (Q j) 5
  have hw5 := caps_width_five width rows hc
  have hlen (j : Nat) (hj : j≤40) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  obtain ⟨h38,h39,_,_,_⟩ := actual_heads width rows hc b hb
  change (Q 38).getD 0 0=6 at h38
  change (Q 39).getD 0 0=10 at h39
  change (Q 40).take 5=[2,0,4,12,18] at bad40
  have p39 : (Q 39).take 5=
      [10,(Q 39).getD 1 0,(Q 39).getD 2 0,(Q 39).getD 3 0,(Q 39).getD 4 0] := by
    rw [five_prefix (Q 39) (by have := hlen 39 (by decide); omega),h39]
  have e39 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 5 (by decide) hw5
  change partialEdgeB 39 ((Q 39).take 5) ((Q 40).take 5) (c 39)=true at e39
  rw [p39,bad40] at e39
  have g39 := partial_bounds 39 _ _ _ e39
  obtain ⟨ha,hz,hx,hy,_⟩ := phase39_bad_predecessor
    ((Q 39).getD 1 0) ((Q 39).getD 2 0) ((Q 39).getD 3 0)
    ((Q 39).getD 4 0) (c 39)
    (g39.1 _ (by simp)) (g39.1 _ (by simp)) (g39.1 _ (by simp))
    (g39.1 _ (by simp)) g39.2 e39
  have fixed39 : (Q 39).take 5=[10,9,11,15,18] := by
    simpa only [ha,hz,hx,hy] using p39
  have p38 : (Q 38).take 5=
      [6,(Q 38).getD 1 0,(Q 38).getD 2 0,(Q 38).getD 3 0,(Q 38).getD 4 0] := by
    rw [five_prefix (Q 38) (by have := hlen 38 (by decide); omega),h38]
  have e38 := caps_window_partial_edge width rows hc b hb
    38 (by decide) 5 (by decide) hw5
  change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38)=true at e38
  rw [p38,fixed39] at e38
  have g38 := partial_bounds 38 _ _ _ e38
  have impossible := phase38_fifth_bound
    ((Q 38).getD 1 0) ((Q 38).getD 2 0) ((Q 38).getD 3 0)
    ((Q 38).getD 4 0) (c 38) 18
    (g38.1 _ (by simp)) (g38.1 _ (by simp)) (g38.1 _ (by simp))
    (g38.1 _ (by simp)) g38.2 e38
  omega

/-- A single shared original40/41/42 history is necessary for the X10 prefix.
The conditional last carry is retained for the actual fifth coefficient. -/
theorem caps_phase43_fourteen_ten_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 4=[11,12,14,10]) :
    let Q (j : Nat) := rows.getD (b+j) []
    (Q 42).take 4=[4,8,15,4] ∧
    (Q 41).take 4=[2,4,7,12] ∧ highCarry (b+41) (Q 41) 4=0 ∧
    (Q 40).take 4=[2,0,4,3] ∧
    ((Q 40).getD 4 0=9 ∨ (Q 40).getD 4 0=18) ∧
    ((Q 40).getD 4 0=9 → highCarry (b+40) (Q 40) 5=0) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a40 := (Q 40).getD 1 0
  let z40 := (Q 40).getD 2 0
  let x40 := (Q 40).getD 3 0
  let y40 := (Q 40).getD 4 0
  let a41 := (Q 41).getD 1 0
  let z41 := (Q 41).getD 2 0
  let x41 := (Q 41).getD 3 0
  let a42 := (Q 42).getD 1 0
  let z42 := (Q 42).getD 2 0
  let x42 := (Q 42).getD 3 0
  change (Q 43).take 4=[11,12,14,10] at h43
  change (Q 42).take 4=[4,8,15,4] ∧
    (Q 41).take 4=[2,4,7,12] ∧ c 41 4=0 ∧
    (Q 40).take 4=[2,0,4,3] ∧
    (y40=9 ∨ y40=18) ∧ (y40=9 → c 40 5=0)
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  obtain ⟨_,_,head40,head41,head42⟩ := actual_heads width rows hc b hb
  change (Q 40).getD 0 0=2 at head40
  change (Q 41).getD 0 0=2 at head41
  change (Q 42).getD 0 0=4 at head42
  have p42 : (Q 42).take 4=[4,a42,z42,x42] := by
    have h := four_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 4=[(Q 42).getD 0 0,a42,z42,x42] at h
    rw [head42] at h
    exact h
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) hw4
  change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at e42
  rw [p42,h43] at e42
  have g42 := partial_bounds 42 _ _ _ e42
  have shape42 := phase42_shape a42 z42 x42 (c 42 4)
    (g42.1 _ (by simp)) (g42.1 _ (by simp))
    (g42.1 _ (by simp)) g42.2 e42
  have p42three : (Q 42).take 3=[4,a42,z42] := by
    have h := congrArg (fun P : List Nat => P.take 3) p42
    simpa only [List.take_take] using h
  have p41 : (Q 41).take 3=[2,a41,z41] := by
    have h := three_prefix (Q 41) (by have := hlen 41 (by decide); omega)
    change (Q 41).take 3=[(Q 41).getD 0 0,a41,z41] at h
    rw [head41] at h
    exact h
  have e41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 3 (by decide) hw3
  change partialEdgeB 41 ((Q 41).take 3) ((Q 42).take 3) (c 41 3)=true at e41
  rw [p41,p42three] at e41
  have g41 := partial_bounds 41 _ _ _ e41
  have shape41 := phase41_shape a41 z41 (c 41 3) a42 z42
    (g41.1 _ (by simp)) (g41.1 _ (by simp)) g41.2
    shape42.1 shape42.2 e41
  have p40 : (Q 40).take 4=[2,a40,z40,x40] := by
    have h := four_prefix (Q 40) (by have := hlen 40 (by decide); omega)
    change (Q 40).take 4=[(Q 40).getD 0 0,a40,z40,x40] at h
    rw [head40] at h
    exact h
  have e40 := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) hw4
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at e40
  rw [p40,p41] at e40
  have g40 := partial_bounds 40 _ _ _ e40
  have ha400 := phase40_head_zero a40 z40 x40 (c 40 4) a41 z41
    (g40.1 _ (by simp)) (g40.1 _ (by simp))
    (g40.1 _ (by simp)) g40.2 e40
  have hz40 := Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven
    width rows hc b hb ha400
  change z40≤7 at hz40
  rw [ha400] at e40
  have link40 := phase40_small_second z40 x40 (c 40 4) a41 z41
    hz40 (g40.1 _ (by simp)) g40.2 e40
  have ha41small : a41≤7 := by omega
  have shape41small : a42=8 ∧ a41=4 ∧
      ((z42=6 ∧ z41=3 ∧ c 41 3=0) ∨
       (z42=15 ∧ z41=7 ∧ c 41 3=1)) := by
    rcases shape41 with h | h
    · exact h
    · omega
  obtain ⟨ha428,ha414,shape41small⟩ := shape41small
  have hz4215 : z42=15 := by
    rcases shape41small with h | h
    · exfalso
      apply Terminal42EightSixCut.caps_phase42_eight_six_excluded
        width rows hc b hb
      simpa only [ha428,h.1] using p42three
    · exact h.1
  have zcarry41 : z41=7 ∧ c 41 3=1 := by
    rcases shape41small with h | h
    · omega
    · exact h.2
  obtain ⟨hz417,hc413⟩ := zcarry41
  have hz404 : z40=4 := by omega
  have p42four : (Q 42).take 4=[4,8,15,x42] := by
    simpa only [ha428,hz4215] using p42
  rw [ha428,hz4215] at e42
  have fourth42 := phase42_fourth x42 (c 42 4)
    (g42.1 _ (by simp)) g42.2 e42
  have p41four : (Q 41).take 4=[2,4,7,x41] := by
    rw [take_succ_getD (Q 41) 3 (by have := hlen 41 (by decide); omega),
      p41,ha414,hz417] <;> rfl
  have e41four := caps_window_partial_edge width rows hc b hb
    41 (by decide) 4 (by decide) hw4
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at e41four
  rw [p41four,p42four] at e41four
  have g41four := partial_bounds 41 _ _ _ e41four
  have step41 := high_carry_step (b+41) (Q 41) 3
    (by have := hlen 41 (by decide); omega)
  change c 41 3=(x41+c 41 4)/10 at step41
  rw [hc413] at step41
  have fourth41 := phase41_fourth x41 (c 41 4) x42
    (g41four.1 _ (by simp)) g41four.2 fourth42 step41.symm e41four
  have p40five : (Q 40).take 5=[2,0,4,x40,y40] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),
      p40,ha400,hz404] <;> rfl
  have e40five := caps_window_partial_edge width rows hc b hb
    40 (by decide) 5 (by decide) hw5
  change partialEdgeB 40 ((Q 40).take 5) ((Q 41).take 4) (c 40 5)=true at e40five
  rw [p40five,p41four] at e40five
  have g40five := partial_bounds 40 _ _ _ e40five
  have bound41 := (phase40_fourth_bound x40 y40 (c 40 5) x41
    (g40five.1 _ (by simp)) (g40five.1 _ (by simp)) g40five.2 e40five).1
  have fixed41 : x42=4 ∧ x41=12 ∧ c 41 4=0 := by
    rcases fourth41 with h | h
    · exact h
    · omega
  obtain ⟨hx424,hx4112,hc414⟩ := fixed41
  rw [hx4112] at e40five
  have choices40 := phase40_fifth_shape x40 y40 (c 40 5)
    (g40five.1 _ (by simp)) (g40five.1 _ (by simp)) g40five.2 e40five
  have fixed40 : x40=3 ∧ (y40=9 ∨ y40=18) := by
    rcases choices40.1 with h | h
    · exact h
    · exfalso
      apply caps_phase40_bad_fourth_excluded width rows hc b hb
      simpa only [h.1,h.2] using p40five
  obtain ⟨hx403,hy40⟩ := fixed40
  refine ⟨?_,?_,hc414,?_,hy40,choices40.2⟩
  · simpa only [hx424] using p42four
  · simpa only [hx4112] using p41four
  · simpa only [ha400,hz404,hx403] using p40

/-- With an actual sixth cell, neither B1 fifth9 nor B2 fifth11 can accompany
the original43 X10 prefix. The same row41 fifth would be both at most7
and at least8. No B14 premise is required. -/
theorem caps_phase43_fourteen_ten_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 4=[11,12,14,10]) :
    (rows.getD (b+43) []).getD 4 0≠9 ∧
    (rows.getD (b+43) []).getD 4 0≠11 := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let y := (Q 40).getD 4 0
  let v40 := (Q 40).getD 5 0
  let v := (Q 41).getD 4 0
  let s := (Q 42).getD 4 0
  let w := (Q 43).getD 4 0
  change w≠9 ∧ w≠11
  obtain ⟨p42,p41,hc41,p40,hy,hy9⟩ :=
    caps_phase43_fourteen_ten_history width rows hc b hb h43
  change (Q 42).take 4=[4,8,15,4] at p42
  change (Q 41).take 4=[2,4,7,12] at p41
  change c 41 4=0 at hc41
  change (Q 40).take 4=[2,0,4,3] at p40
  change y=9 ∨ y=18 at hy
  change y=9 → c 40 5=0 at hy9
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have p40five : (Q 40).take 5=[2,0,4,3,y] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),
      p40] <;> rfl
  have p40six : (Q 40).take 6=[2,0,4,3,y,v40] := by
    rw [take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),
      p40five] <;> rfl
  have e40 := caps_window_partial_edge width rows hc b hb
    40 (by decide) 6 (by decide) hw6
  change partialEdgeB 40 ((Q 40).take 6) ((Q 41).take 5) (c 40 6)=true at e40
  rw [p40six] at e40
  have g40 := partial_bounds 40 _ _ _ e40
  have step40 := high_carry_step (b+40) (Q 40) 5
    (by have := hlen 40 (by decide); omega)
  change c 40 5=(v40+c 40 6)/10 at step40
  have hz40 : y=9 → (v40+c 40 6)/10=0 := by
    intro h
    exact step40.symm.trans (hy9 h)
  have large := b_history_forces_large41 y v40 (c 40 6)
    ((Q 41).take 5) (g40.1 _ (by simp)) g40.2 hy hz40 e40
  have large41 : 8≤v := by
    simpa only [getD_take_lt (Q 41) 5 4 (by decide)] using large
  have p41five : (Q 41).take 5=[2,4,7,12,v] := by
    rw [take_succ_getD (Q 41) 4 (by have := hlen 41 (by decide); omega),
      p41] <;> rfl
  have p42five : (Q 42).take 5=[4,8,15,4,s] := by
    rw [take_succ_getD (Q 42) 4 (by have := hlen 42 (by decide); omega),
      p42] <;> rfl
  have e41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 5 (by decide) hw5
  change partialEdgeB 41 ((Q 41).take 5) ((Q 42).take 5) (c 41 5)=true at e41
  rw [p41five] at e41
  have g41 := partial_bounds 41 _ _ _ e41
  have output41 : s=(v+1)%10+(v+c 41 5)%10 := by
    have h := phase41_fifth_coordinate v (c 41 5) ((Q 42).take 5) e41
    simpa only [getD_take_lt (Q 42) 5 4 (by decide)] using h
  have step41 := high_carry_step (b+41) (Q 41) 4
    (by have := hlen 41 (by decide); omega)
  change c 41 4=(v+c 41 5)/10 at step41
  rw [hc41] at step41
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42
  rw [p42five] at e42
  have g42 := partial_bounds 42 _ _ _ e42
  have output42 : w=s%10+(4+(s+c 42 5)/10)%10 := by
    have h := phase42_fifth_coordinate s (c 42 5) ((Q 43).take 5) e42
    simpa only [getD_take_lt (Q 43) 5 4 (by decide)] using h
  have contradiction (hw : w=9 ∨ w=11) : False := by
    have small := b_fifth_forces_small41 v (c 41 5) s (c 42 5) w
      (g41.1 _ (by simp)) g41.2 (g42.1 _ (by simp)) g42.2
      step41.symm output41 output42 hw
    omega
  exact ⟨fun h => contradiction (Or.inl h),fun h => contradiction (Or.inr h)⟩

#print axioms caps_phase43_fourteen_ten_history
#print axioms caps_phase43_fourteen_ten_fifth_excluded
end W20ScalarT240.Terminal43BTenCut
