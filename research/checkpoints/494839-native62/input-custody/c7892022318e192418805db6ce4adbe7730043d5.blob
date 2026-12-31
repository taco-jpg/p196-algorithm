import P196.W20ScalarT240.Terminal73FifteenThirteenSixteenClosedAlgebra

namespace W20ScalarT240.Terminal73FifteenLateRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate73 (x a : Nat) :
    (step 73 [11,12,15,13,x] a).getD 4 0=
      (x+1)%10+(x+a)%10 := by rfl

theorem coordinate74 (u b : Nat) :
    (step 74 [4,6,12,8,u] b).getD 4 0=
      u%10+(8+(u+b)/10)%10 := by rfl

theorem coordinate75 (v c : Nat) :
    (step 75 [10,10,9,11,v] c).getD 4 0=
      (v+1)%10+(v+c)%10 := by rfl

theorem coordinate76 (C : Fin 2) (w d : Nat) :
    (step 76 [1,2,0,3+C.val,w] d).getD 3 0=
      w%10+(3+C.val+(w+d)/10)%10 := by
  have choices : C.val=0 ∨ C.val=1 := by have h := C.isLt; omega
  rcases choices with h | h <;> simp only [h] <;> rfl

theorem middle_bounds (x a b u v : Nat)
    (hx0 : 10≤x) (hx1 : x≤15) (ha : a≤1) (hb : b≤1)
    (image73 : u=(x+1)%10+(x+a)%10)
    (image74 : v=u%10+(8+(u+b)/10)%10) :
    1≤u ∧ u≤12 ∧ 9≤v ∧ v≤18 := by
  have ub : 1≤u ∧ u≤12 := by omega
  have quotient : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
  rcases quotient with q0 | q1
  · rw [q0] at image74
    change v=u%10+8 at image74
    omega
  · rw [q1] at image74
    change v=u%10+9 at image74
    omega

theorem zero75_impossible (v c d e w r : Nat)
    (hv0 : 9≤v) (hv1 : v≤18) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate75 : (v+c)/10=0)
    (image75 : w=(v+1)%10+(v+c)%10)
    (image76 : r=w%10+(3+(w+d)/10)%10)
    (gate77 : (r+e)/10=0) : False := by
  have v9 : v=9 := by omega
  have c0 : c=0 := by omega
  have w9 : w=9 := by omega
  omega

theorem fourth77_lower (w d : Nat) (hw : w≤18) (hd : d≤1) :
    4≤w%10+(4+(w+d)/10)%10 := by
  have quotient : (w+d)/10≤1 := by omega
  have tail : 4+(w+d)/10<10 := by omega
  rw [Nat.mod_eq_of_lt tail]
  omega

theorem step77_literal (r e E : Nat) (hE : E≤1)
    (link : E=(r+e)/10) :
    step 77 [3,2,4,r] e=
      [7,4,8+E,r%10+(r+e)%10] := by
  change [4+(3+(2+(4+(r+e)/10)/10)/10)%10,
    2+(2+(4+(r+e)/10)/10)%10,
    4+(4+(r+e)/10)%10,r%10+(r+e)%10]=_
  rw [←link]
  have choices : E=0 ∨ E=1 := by omega
  rcases choices with h | h <;> simp only [h] <;> rfl

theorem step78_literal (E y f F : Nat) (hE : E≤1) (hF : F≤1)
    (link : F=(y+f)/10) :
    step 78 [7,4,8+E,y] f=
      [8,11,12+E+(8+E+F)/10,y%10+(8+E+F)%10] := by
  change [7+1,4+(7+(4+(8+E+(y+f)/10)/10)/10)%10,
    (8+E)%10+(4+(8+E+(y+f)/10)/10)%10,
    (y+(8+E)/10)%10+(8+E+(y+f)/10)%10]=_
  rw [←link]
  have ec : E=0 ∨ E=1 := by omega
  have fc : F=0 ∨ F=1 := by omega
  rcases ec with he | he <;> rcases fc with hf | hf <;>
    simp only [he,hf] <;> rfl

theorem step79_literal (z g : Nat) (link : (z+g)/10=1) :
    step 79 [8,11,12,z] g=[17,3,6,(z+1)%10+(z+g)%10] := by
  change [8+(8+(11+(12+(z+g)/10)/10)/10)%10,
    1+(11+(12+(z+g)/10)/10)%10,
    3+(12+(z+g)/10)%10,(z+1)%10+(z+g)%10]=_
  rw [link]

theorem one78_corner (y z f g : Nat)
    (hy : y≤18) (hf : f≤1) (hg : g≤1)
    (gate78 : (y+f)/10=1) (image78 : z=y%10)
    (gate79 : (z+g)/10=1) :
    y=9 ∧ f=1 ∧ g=1 := by
  have remainder : y%10<10 := Nat.mod_lt _ (by decide)
  have z9 : z=9 := by omega
  have y9 : y=9 := by omega
  exact ⟨y9,by omega,by omega⟩

def LatePort (r e g : Nat) : Prop :=
  (r=5 ∧ (e=0 → g=1)) ∨
  (r=7 ∧ e=1 ∧ g=1) ∨
  (r=8 ∧ e=0 ∧ g=0)

theorem late_selected (r e f g y z t F : Nat)
    (hr0 : 4≤r) (hr1 : r≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hF : F≤1)
    (gate77 : (r+e)/10=0)
    (image77 : y=r%10+(r+e)%10)
    (gate78 : F=(y+f)/10)
    (image78 : z=y%10+(8+F)%10)
    (gate79 : (z+g)/10=1)
    (image79 : t=(z+1)%10+(z+g)%10)
    (cover : t=0 ∨ t=1 ∨ t=2 ∨ t=10 ∨ t=11) :
    F=1 ∧ LatePort r e g := by
  have rmod : r%10=r := by omega
  have rem77 : (r+e)%10=r+e := by omega
  rw [rmod,rem77] at image77
  have yimage : y=2*r+e := by omega
  have ybounds : 8≤y ∧ y≤18 := by omega
  have tail78 : (8+F)%10=8+F := by omega
  rw [tail78] at image78
  have yrem_bound : y%10<10 := Nat.mod_lt _ (by decide)
  have zupper : z≤18 := by omega
  have zlower : 9≤z := by omega
  have znext : (z+1)/10=1 := by omega
  have timage : t+20=2*z+1+g := by omega
  have tupper : t≤11 := by omega
  clear image77 image79
  have F1 : F=1 := by
    have fc : F=0 ∨ F=1 := by omega
    rcases fc with F0 | F1
    · have ysmall : y<10 := by omega
      have yr : y%10=y := Nat.mod_eq_of_lt ysmall
      rw [yr] at image78
      omega
    · exact F1
  have ylower : 10≤y := by
    by_cases small : y<10
    · have yr : y%10=y := Nat.mod_eq_of_lt small
      rw [yr] at image78
      omega
    · omega
  have zlink : z+1=y := by omega
  have combined : t+21=4*r+2*e+g := by omega
  clear image78 gate77 gate78 gate79
  have rc : r=5 ∨ r=7 ∨ r=8 := by
    rcases cover with t0 | t1 | t2 | t10 | t11 <;> omega
  refine ⟨F1,?_⟩
  unfold LatePort
  rcases rc with r5 | r7 | r8
  · left
    refine ⟨r5,?_⟩
    intro e0
    omega
  · right
    left
    refine ⟨r7,?_,?_⟩ <;>
      rcases cover with t0 | t1 | t2 | t10 | t11 <;> omega
  · right
    right
    refine ⟨r8,?_,?_⟩ <;>
      rcases cover with t0 | t1 | t2 | t10 | t11 <;> omega

def SourcePort (x a c r : Nat) : Prop :=
  (r=5 ∧ ((x=10 ∧ a=1 ∧ c=0) ∨ (x=12 ∧ a=1 ∧ c=1) ∨
    (x=15 ∧ a=0 ∧ c=0))) ∨
  (r=7 ∧ ((x=11 ∧ a=0 ∧ c=0) ∨ (x=13 ∧ a=0 ∧ c=1) ∨
    (x=15 ∧ a=1 ∧ c=0))) ∨
  (r=8 ∧ ((x=11 ∧ a=0 ∧ c=1) ∨ (x=13 ∧ a=1 ∧ c=0) ∨
    (x=15 ∧ a=1 ∧ c=1)))

theorem source_selected (x a b c d u v w r : Nat)
    (hx0 : 10≤x) (hx1 : x≤15)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image73 : u=(x+1)%10+(x+a)%10)
    (image74 : v=u%10+(8+(u+b)/10)%10)
    (gate75 : (v+c)/10=1)
    (image75 : w=(v+1)%10+(v+c)%10)
    (image76 : r=w%10+(4+(w+d)/10)%10)
    (rcover : r=5 ∨ r=7 ∨ r=8) : SourcePort x a c r := by
  obtain ⟨uLower,uUpper,vLower,vUpper⟩ :=
    middle_bounds x a b u v hx0 hx1 ha hb image73 image74
  have sourceLinear : u+19=2*x+a := by omega
  have quotient74 : (u+b)/10≤1 := by omega
  have quotient74Cases : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
  have rem74 : (8+(u+b)/10)%10=8+(u+b)/10 := by omega
  rw [rem74] at image74
  have vnext : (v+1)/10=1 := by omega
  have middleLinear : w+20=2*v+1+c := by omega
  have wUpper : w≤18 := by omega
  have quotient76 : (w+d)/10≤1 := by omega
  have rem76 : (4+(w+d)/10)%10=4+(w+d)/10 := by omega
  rw [rem76] at image76
  clear image73 image75 gate75
  have xc : x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by omega
  have ac : a=0 ∨ a=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  unfold SourcePort
  rcases xc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases rcover with rfl | rfl | rfl <;>
    rcases quotient74Cases with q | q <;>
    rw [q] at image74 <;> omega

theorem source_values (x a c r : Nat) (p : SourcePort x a c r) :
    x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=15 := by
  unfold SourcePort at p
  rcases p with ⟨r5,⟨x10,a1,c0⟩ | ⟨x12,a1,c1⟩ | ⟨x15,a0,c0⟩⟩ |
    ⟨r7,⟨x11,a0,c0⟩ | ⟨x13,a0,c1⟩ | ⟨x15,a1,c0⟩⟩ |
    ⟨r8,⟨x11,a0,c1⟩ | ⟨x13,a1,c0⟩ | ⟨x15,a1,c1⟩⟩ <;> omega

#print axioms coordinate73
#print axioms coordinate74
#print axioms coordinate75
#print axioms coordinate76
#print axioms middle_bounds
#print axioms zero75_impossible
#print axioms fourth77_lower
#print axioms step77_literal
#print axioms step78_literal
#print axioms step79_literal
#print axioms one78_corner
#print axioms late_selected
#print axioms source_selected
#print axioms source_values
end W20ScalarT240.Terminal73FifteenLateRefined
