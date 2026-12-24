import P196.W20ScalarT240.Head45FourEarlierSeconds
import P196.W20ScalarT240.Terminal44B14Boundary
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-!
Common head4 earlier history for the D5/D14 phase46 four-prefix family.
The theorem retains original capsB, actual45 head4, and actual46
second15/third6-or15/fourth8-or17. It fixes SAME original43..45 prefixes.
It does not assert that either complete D branch is impossible.

Coordinate/list helpers are credited to Terminal48B14Head,
Terminal44B14Boundary, Terminal48C5Earlier and JointPhysical.
Only symbolic coefficient arithmetic and existing actual-row projections
are used. No finite census, native query or scalar-period assumption.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal45DHeadFour
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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

private theorem coordinates45 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [4,a,z,x] dst c=true) :
    dst.getD 0 0=5+(4+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=a%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 45 [4,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase45_choices (a z x c u v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (hu : u=6 ∨ u=15) (hv : v=8 ∨ v=17)
    (he : partialEdgeB 45 [4,a,z,x] [9,15,u,v] c=true) :
    a=7 ∧
      ((z=13 ∧ x=3 ∧ c=1) ∨
       (z=13 ∧ x=8 ∧ c=0) ∨
       (z=17 ∧ x=13 ∧ c=1) ∨
       (z=17 ∧ x=18 ∧ c=0)) := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates45 a z x c [9,15,u,v] he
  change 9=5+(4+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 15=a%10+(a+(z+(x+c)/10)/10)%10 at e1
  change u=(z+a/10)%10+(z+(x+c)/10)%10 at e2
  change v=(x+(z+a/10)/10)%10+(x+c)%10 at e3
  have h1zero : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have ha7 : a=7 := by omega
  subst a
  have h2one : (z+(x+c)/10)/10=1 := by omega
  change u=z%10+(z+(x+c)/10)%10 at e2
  have bz : (z=13 ∧ (x+c)/10=0) ∨
      (z=17 ∧ (x+c)/10=1) := by
    rcases hu with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  refine ⟨rfl,?_⟩
  rcases bz with ⟨rfl,hx0⟩ | ⟨rfl,hx1⟩
  · change v=(x+1)%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · change v=(x+1)%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

private theorem coordinates44 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,a,z,x,y] dst c=true) :
    dst.getD 0 0=a%10+(3+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 1 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 44 [3,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase44_third_bound (a z x y c Z X : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,a,z,x,y] [4,7,Z,X] c=true) :
    Z≤16 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,_⟩ := coordinates44 a z x y c [4,7,Z,X] he
  change 4=a%10+(3+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 7=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change Z=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  have ha' : a=1 ∨ a=10 := by omega
  have hz' : z=6 ∨ z=15 := by
    rcases ha' with rfl | rfl <;> omega
  have hlo : (x+(z+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (z+(x+(y+c)/10)/10)%10≤7 := by
    rcases hz' with rfl | rfl <;> omega
  omega

private theorem phase44_fifth_choices (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,a,z,x,y] [4,7,13,8] c=true) :
    (z=6 ∨ z=15) ∧ (x=7 ∨ x=16) ∧ (y=1 ∨ y=10) := by
  obtain ⟨_,hz',hx',_⟩ :=
    Terminal44B14Boundary.phase44_four_seven_thirteen_bound
      a z x y c 8 ha hz hx hy hc he
  have e := (coordinates44 a z x y c [4,7,13,8] he).2.2.2
  change 8=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e
  have hnear : (y+c)/10≤1 := by omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (z+a/10)/10≤1 := by omega
  refine ⟨hz',hx',?_⟩
  rcases hx' with rfl | rfl
  · have hl : (7+(z+a/10)/10)/10=0 := by omega
    have hh : (7+(y+c)/10)%10=7+(y+c)/10 := by omega
    rw [hl,hh] at e
    omega
  · have hl : (16+(z+a/10)/10)/10=1 := by omega
    have hh : (16+(y+c)/10)%10=6+(y+c)/10 := by omega
    rw [hl,hh] at e
    omega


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

private theorem phase43_choices (a x y c A X Y : Nat)
    (ha0 : 5≤a) (ha : a≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (hA : A=6 ∨ A=15) (hX : X=7 ∨ X=16) (hY : Y=1 ∨ Y=10)
    (he : partialEdgeB 43 [11,10,a,x,y] [3,1,A,X,Y] c=true) :
    a=7 ∧ A=15 ∧
      ((x=3 ∧ y=10 ∧ c=1 ∧ X=7 ∧ Y=1) ∨
       (x=3 ∧ y=15 ∧ c=0 ∧ X=7 ∧ Y=10) ∨
       (x=8 ∧ y=0 ∧ c=1 ∧ X=16 ∧ Y=1) ∨
       (x=8 ∧ y=5 ∧ c=0 ∧ X=16 ∧ Y=10)) := by
  have hout := stationary_output 43 [11,10,a,x,y] [3,1,A,X,Y] c (by decide) he
  have e1 := congrArg (fun Q : List Nat => Q.getD 1 0) hout
  have e2 := congrArg (fun Q : List Nat => Q.getD 2 0) hout
  have e3 := congrArg (fun Q : List Nat => Q.getD 3 0) hout
  have e4 := congrArg (fun Q : List Nat => Q.getD 4 0) hout
  change 1+(10+(a+(x+(y+c)/10)/10)/10)%10=1 at e1
  change (a+1)%10+(a+(x+(y+c)/10)/10)%10=A at e2
  change (x+(a+1)/10)%10+(x+(y+c)/10)%10=X at e3
  change (y+(x+(a+1)/10)/10)%10+(y+c)%10=Y at e4
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (a+(x+(y+c)/10)/10)/10≤1 := by omega
  have h2zero : (a+(x+(y+c)/10)/10)/10=0 := by omega
  have da : a=7 ∧ A=15 ∧ (x+(y+c)/10)/10=0 := by
    rcases hA with rfl | rfl
    · omega
    · exact ⟨by omega,rfl,by omega⟩
  obtain ⟨rfl,rfl,h3zero⟩ := da
  change x%10+(x+(y+c)/10)%10=X at e3
  have dx : (x=3 ∧ (y+c)/10=1 ∧ X=7) ∨
      (x=8 ∧ (y+c)/10=0 ∧ X=16) := by
    rcases hX with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩
  refine ⟨rfl,rfl,?_⟩
  rcases dx with ⟨rfl,hq,rfl⟩ | ⟨rfl,hq,rfl⟩
  · change y%10+(y+c)%10=Y at e4
    rcases hY with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega,rfl,rfl⟩)
  · change y%10+(y+c)%10=Y at e4
    rcases hY with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega,rfl,rfl⟩))

private theorem coordinates42five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x,y] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 42 [4,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase42_fifth_bounds (a z x y c X Y : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x,y] [11,10,7,X,Y] c=true) :
    (X=3 → Y≤12) ∧ (X=8 → 6≤Y) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have b1 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
      (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42five a z x y c [11,10,7,X,Y] he
  change 10=a%10+(4+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 7=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change X=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change Y=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ha' : a=6 ∨ a=15 := by
    rcases b1 with h | h <;> rw [h] at e1 <;> omega
  have hz' : z=1 ∨ z=10 := by
    rcases ha' with rfl | rfl <;>
      rcases b2 with h | h <;> rw [h] at e2 <;> omega
  have hlo : (y+(x+(z+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  constructor
  · intro hX
    subst X
    have hx' : x=2 ∨ x=11 := by
      rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        rcases b3 with h | h <;> simp [h] at e3 <;> omega
    rcases hx' with rfl | rfl <;> omega
  · intro hX
    subst X
    have hx' : x=7 ∨ x=16 := by
      rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        rcases b3 with h | h <;> simp [h] at e3 <;> omega
    rcases hx' with rfl | rfl <;> omega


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

/-- Necessary shared43..45 history for actual head4 and the D phase46
four-prefix family. Every carry is an actual suffix carry of the same row. -/
theorem caps_d_head_four_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hhead45 : (rows.getD (b+45) []).getD 0 0=4)
    (hsecond46 : (rows.getD (b+46) []).getD 1 0=15)
    (hthird46 : (rows.getD (b+46) []).getD 2 0=6 ∨
      (rows.getD (b+46) []).getD 2 0=15)
    (hfourth46 : (rows.getD (b+46) []).getD 3 0=8 ∨
      (rows.getD (b+46) []).getD 3 0=17) :
    let Q (s : Nat) := rows.getD (b+s) []
    (Q 45).take 4=[4,7,13,8] ∧ highCarry (b+45) (Q 45) 4=0 ∧
      (Q 44).take 5=[3,1,15,7,1] ∧
      (Q 43).take 5=[11,10,7,3,10] ∧ highCarry (b+43) (Q 43) 5=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw5 := caps_width_five width rows hc
  change a 45 0=4 at hhead45
  change a 46 1=15 at hsecond46
  change a 46 2=6 ∨ a 46 2=15 at hthird46
  change a 46 3=8 ∨ a 46 3=17 at hfourth46
  have hlen (s : Nat) (hs : s≤46) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p3 (s : Nat) (hs : s≤46) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have p4 (s : Nat) (hs : s≤46) :
      (Q s).take 4=[a s 0,a s 1,a s 2,a s 3] :=
    four_prefix (Q s) (by have := hlen s hs; omega)
  have p5 (s : Nat) (hs : s≤46) :
      (Q s).take 5=[a s 0,a s 1,a s 2,a s 3,a s 4] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  have edge (s : Nat) (hs : s≤45) (k : Nat) (hk0 : 0<k) (hk5 : k≤5) :
      partialEdgeB s ((Q s).take k) ((Q (s+1)).take (k-advance s)) (c s k)=true :=
    caps_window_partial_edge width rows hc b hb s (by omega) k hk0 (by omega)
  have inlet (s : Nat) (hs : s≤45) (k : Nat) (hk0 : 0<k) (hk5 : k≤5) :
      c s k≤1 :=
    (partial_bounds s _ _ _ (edge s hs k hk0 hk5)).2
  have val (s : Nat) (hs : s≤45) (j : Nat) (hj : j<5) : a s j≤18 := by
    have ee := edge s hs 5 (by decide) (by decide)
    rw [p5 s (by omega)] at ee
    have gg := (partial_bounds s _ _ _ ee).1
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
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
  have e45four := edge 45 (by decide) 4 (by decide) (by decide)
  change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) (c 45 4)=true at e45four
  rw [p4 45 (by decide),p4 46 (by decide),hhead45,heads.2.2.2,hsecond46] at e45four
  obtain ⟨ha45,choices45⟩ := phase45_choices (a 45 1) (a 45 2) (a 45 3) (c 45 4)
    (a 46 2) (a 46 3) (val 45 (by decide) 1 (by decide))
    (val 45 (by decide) 2 (by decide)) (val 45 (by decide) 3 (by decide))
    (inlet 45 (by decide) 4 (by decide) (by decide)) hthird46 hfourth46 e45four
  have e44five := edge 44 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44five
  rw [p5 44 (by decide),p4 45 (by decide),heads.2.2.1,hhead45,ha45] at e44five
  have upper45 := phase44_third_bound
    (a 44 1) (a 44 2) (a 44 3) (a 44 4) (c 44 5) (a 45 2) (a 45 3)
    (val 44 (by decide) 1 (by decide)) (val 44 (by decide) 2 (by decide))
    (val 44 (by decide) 3 (by decide)) (val 44 (by decide) 4 (by decide))
    (inlet 44 (by decide) 5 (by decide) (by decide)) e44five
  have selected45 : a 45 2=13 ∧ a 45 3=8 ∧ c 45 4=0 := by
    rcases choices45 with ⟨hz,hx,hc4⟩ | ⟨hz,hx,hc4⟩ |
      ⟨hz,hx,hc4⟩ | ⟨hz,hx,hc4⟩
    · have ee := e44five
      rw [hz,hx] at ee
      have low := Terminal44B14Boundary.phase44_four_seven_thirteen_bound
        (a 44 1) (a 44 2) (a 44 3) (a 44 4) (c 44 5) 3
        (val 44 (by decide) 1 (by decide)) (val 44 (by decide) 2 (by decide))
        (val 44 (by decide) 3 (by decide)) (val 44 (by decide) 4 (by decide))
        (inlet 44 (by decide) 5 (by decide) (by decide)) ee
      omega
    · exact ⟨hz,hx,hc4⟩
    · omega
    · omega
  obtain ⟨hz45,hx45,hc45four⟩ := selected45
  rw [hz45,hx45] at e44five
  obtain ⟨hz44cases,hx44cases,hy44cases⟩ := phase44_fifth_choices
    (a 44 1) (a 44 2) (a 44 3) (a 44 4) (c 44 5)
    (val 44 (by decide) 1 (by decide)) (val 44 (by decide) 2 (by decide))
    (val 44 (by decide) 3 (by decide)) (val 44 (by decide) 4 (by decide))
    (inlet 44 (by decide) 5 (by decide) (by decide)) e44five
  obtain ⟨ha43,ha44,hc43two⟩ :=
    Head45FourEarlierSeconds.caps_head45_four_earlier_seconds width rows hc b hb hhead45
  change a 43 1=10 at ha43
  change a 44 1=1 at ha44
  have e42three := edge 42 (by decide) 3 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 3) ((Q 43).take 3) (c 42 3)=true at e42three
  rw [p3 42 (by decide),p3 43 (by decide),heads.1,heads.2.1,ha43] at e42three
  have hz43lower := phase42_third_lower (a 42 1) (a 42 2) (c 42 3) (a 43 2)
    (val 42 (by decide) 1 (by decide)) (val 42 (by decide) 2 (by decide))
    (inlet 42 (by decide) 3 (by decide) (by decide)) e42three
  have e43five := edge 43 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true at e43five
  rw [p5 43 (by decide),p5 44 (by decide),heads.2.1,ha43,heads.2.2.1,ha44] at e43five
  obtain ⟨hz43,hz44,choices43⟩ := phase43_choices
    (a 43 2) (a 43 3) (a 43 4) (c 43 5) (a 44 2) (a 44 3) (a 44 4)
    hz43lower (val 43 (by decide) 2 (by decide)) (val 43 (by decide) 3 (by decide))
    (val 43 (by decide) 4 (by decide)) (inlet 43 (by decide) 5 (by decide) (by decide))
    hz44cases hx44cases hy44cases e43five
  have e42five := edge 42 (by decide) 5 (by decide) (by decide)
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42five
  rw [p5 42 (by decide),p5 43 (by decide),heads.1,heads.2.1,ha43,hz43] at e42five
  have bounds43 := phase42_fifth_bounds
    (a 42 1) (a 42 2) (a 42 3) (a 42 4) (c 42 5) (a 43 3) (a 43 4)
    (val 42 (by decide) 1 (by decide)) (val 42 (by decide) 2 (by decide))
    (val 42 (by decide) 3 (by decide)) (val 42 (by decide) 4 (by decide))
    (inlet 42 (by decide) 5 (by decide) (by decide)) e42five
  have selected43 : a 43 3=3 ∧ a 43 4=10 ∧ c 43 5=1 ∧ a 44 3=7 ∧ a 44 4=1 := by
    rcases choices43 with ⟨hx,hy,hc5,hX,hY⟩ | ⟨hx,hy,hc5,hX,hY⟩ |
      ⟨hx,hy,hc5,hX,hY⟩ | ⟨hx,hy,hc5,hX,hY⟩
    · exact ⟨hx,hy,hc5,hX,hY⟩
    · have := bounds43.1 hx
      omega
    · have := bounds43.2 hx
      omega
    · have := bounds43.2 hx
      omega
  obtain ⟨hx43,hy43,hc43five,hx44,hy44⟩ := selected43
  refine ⟨?_,hc45four,?_,?_,hc43five⟩
  · rw [p4 45 (by decide),hhead45,ha45,hz45,hx45]
  · rw [p5 44 (by decide),heads.2.2.1,ha44,hz44,hx44,hy44]
  · rw [p5 43 (by decide),heads.2.1,ha43,hz43,hx43,hy43]

#print axioms caps_d_head_four_history
end W20ScalarT240.Terminal45DHeadFour
