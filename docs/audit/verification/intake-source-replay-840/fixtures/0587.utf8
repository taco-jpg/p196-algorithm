import P196.W20ScalarT240.Terminal5TenThirdAlgebra

namespace W20ScalarT240.Terminal5TenThreeNineFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fourth6 (u a : Nat) : Nat := u%10+(u+a)%10
def fourth7 (v b : Nat) : Nat := v%10+(8+(v+b)/10)%10
def fourth8 (w c : Nat) : Nat := w%10+(w+c)%10
def third9 (x d : Nat) : Nat := (x+1)%10+(17+(x+d)/10)%10
def third10 (y e : Nat) : Nat := (y+1)%10+(y+e)%10
def third11 (z f : Nat) : Nat := z%10+(5+(z+f)/10)%10

theorem image5_fourth (u a : Nat) :
    (step 5 [7,10,3,u] a).getD 3 0=fourth6 u a := by rfl

theorem image6_fourth (v b : Nat) :
    (step 6 [15,0,8,v] b).getD 3 0=fourth7 v b := by rfl

theorem image7_fourth (w c : Nat) :
    (step 7 [10,6,8,w] c).getD 3 0=fourth8 w c := by rfl

theorem image8_third (x d : Nat) :
    (step 8 [1,13,17,x] d).getD 2 0=third9 x d := by rfl

theorem image9_third (y e : Nat) :
    (step 9 [5,12,y] e).getD 2 0=third10 y e := by rfl

theorem image10_third (z f : Nat) :
    (step 10 [11,5,z] f).getD 2 0=third11 z f := by rfl

theorem selected_three_cuts (a c : Nat)
    (old : Terminal5TenThird.Selection 3 a c) : a=1 ∧ c=1 := by
  rcases old with first | second | third | fourth
  · omega
  · exact ⟨second.2.1,second.2.2⟩
  · omega
  · omega

theorem old_third7 (b : Nat) (hb : b≤1) :
    Terminal5TenThird.v7 8 b=8 := by
  have quotient : (8+b)/10=0 := Nat.div_eq_of_lt (by omega)
  change 8+(8+b)/10=8
  rw [quotient]

/-- The old phase7 and phase9 carries act on these same new coordinates.
No relation between the separate b,c,d,e suffix cuts is assumed. -/
theorem nine_forced (u a b c d e v w x y : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (choices : u=9 ∨ u=10)
    (gate5 : (u+a)/10=1)
    (image5 : v=fourth6 u a) (image6 : w=fourth7 v b)
    (image7 : x=fourth8 w c) (image8 : y=third9 x d)
    (gate7 : (w+c)/10=1) (gate9 : (y+e)/10=1) :
    u=9 ∧ a=1 ∧ v=9 ∧ w=17+b ∧ x=14+2*b+c ∧ y=13+2*b+c := by
  rcases choices with u9 | u10
  · have aone : a=1 := by omega
    have v9 : v=9 := by
      rw [u9,aone] at image5
      exact image5
    have wvalue : w=17+b := by
      have quotient : (9+b)/10=b := by omega
      have residue : (8+b)%10=8+b := Nat.mod_eq_of_lt (by omega)
      rw [v9] at image6
      change w=9+(8+(9+b)/10)%10 at image6
      rw [quotient,residue] at image6
      omega
    have xvalue : x=14+2*b+c := by
      have wl : 17≤w := by omega
      have wh : w≤18 := by omega
      have first : w%10=w-10 := by omega
      have second : (w+c)%10=w+c-10 := by omega
      change x=w%10+(w+c)%10 at image7
      rw [first,second] at image7
      omega
    have yvalue : y=13+2*b+c := by
      have xl : 14≤x := by omega
      have xh : x≤17 := by omega
      have quotient : (x+d)/10=1 := by omega
      have residue : (x+1)%10=x-9 := by omega
      change y=(x+1)%10+(17+(x+d)/10)%10 at image8
      rw [quotient,residue] at image8
      change y=x-9+8 at image8
      omega
    exact ⟨u9,aone,v9,wvalue,xvalue,yvalue⟩
  · have va : v=a := by
      have residue : (10+a)%10=a := by omega
      rw [u10] at image5
      change v=0+(10+a)%10 at image5
      rw [residue,Nat.zero_add] at image5
      exact image5
    have wa : w=8+a := by
      have quotient : (a+b)/10=0 := Nat.div_eq_of_lt (by omega)
      have residue : a%10=a := Nat.mod_eq_of_lt (by omega)
      rw [va] at image6
      change w=a%10+(8+(a+b)/10)%10 at image6
      rw [quotient,residue] at image6
      change w=a+8 at image6
      omega
    have aone : a=1 := by omega
    have cone : c=1 := by omega
    have w9 : w=9 := by omega
    have x9 : x=9 := by
      rw [w9,cone] at image7
      exact image7
    have yvalue : y=7+d := by
      have quotient : (9+d)/10=d := by omega
      have residue : (17+d)%10=7+d := by omega
      rw [x9] at image8
      change y=0+(17+(9+d)/10)%10 at image8
      rw [quotient,residue,Nat.zero_add] at image8
      exact image8
    omega

theorem third10_expression (b c e y z : Nat)
    (hb : b≤1) (hc : c≤1) (he : e≤1)
    (yvalue : y=13+2*b+c) (image : z=third10 y e) :
    z=7+4*b+2*c+e ∧ 7≤z ∧ z≤14 := by
  have yl : 13≤y := by omega
  have yh : y≤16 := by omega
  have first : (y+1)%10=y-9 := by omega
  have second : (y+e)%10=y+e-10 := by omega
  change z=(y+1)%10+(y+e)%10 at image
  rw [first,second] at image
  exact ⟨by omega,by omega,by omega⟩

theorem third11_lower (z f t : Nat)
    (zl : 7≤z) (zh : z≤14) (hf : f≤1)
    (image : t=third11 z f) : 6≤t := by
  change t=z%10+(5+(z+f)/10)%10 at image
  have quotient : (z+f)/10≤1 := by omega
  have highsmall : 5+(z+f)/10<10 := by omega
  rw [Nat.mod_eq_of_lt highsmall] at image
  by_cases small : z<10
  · rw [Nat.mod_eq_of_lt small] at image
    omega
  · have residue : z%10=z-10 := by omega
    have one : (z+f)/10=1 := by omega
    rw [residue,one] at image
    omega

theorem third11_six_inverse (z f : Nat)
    (zl : 7≤z) (zh : z≤14) (hf : f≤1)
    (six : third11 z f=6) : z=10 := by
  change z%10+(5+(z+f)/10)%10=6 at six
  have quotient : (z+f)/10≤1 := by omega
  have highsmall : 5+(z+f)/10<10 := by omega
  rw [Nat.mod_eq_of_lt highsmall] at six
  by_cases small : z<10
  · rw [Nat.mod_eq_of_lt small] at six
    omega
  · have residue : z%10=z-10 := by omega
    have one : (z+f)/10=1 := by omega
    rw [residue,one] at six
    omega

def Selected (u a b c e v w x y z t : Nat) : Prop :=
  u=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧ e=1 ∧
    v=9 ∧ w=17 ∧ x=15 ∧ y=14 ∧ z=10 ∧ t=6

theorem selected (u a b c d e f v w x y z t : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (choices : u=9 ∨ u=10) (gate5 : (u+a)/10=1)
    (im5 : v=fourth6 u a) (im6 : w=fourth7 v b)
    (im7 : x=fourth8 w c) (im8 : y=third9 x d)
    (im9 : z=third10 y e) (im10 : t=third11 z f)
    (gate7 : (w+c)/10=1) (gate9 : (y+e)/10=1)
    (six : t=6) : Selected u a b c e v w x y z t := by
  obtain ⟨u9,a1,v9,wvalue,xvalue,yvalue⟩ :=
    nine_forced u a b c d e v w x y ha hb hc hd he
      choices gate5 im5 im6 im7 im8 gate7 gate9
  have zexpr := third10_expression b c e y z hb hc he yvalue im9
  have zten : z=10 :=
    third11_six_inverse z f zexpr.2.1 zexpr.2.2 hf (im10.symm.trans six)
  have bzero : b=0 := by omega
  have cone : c=1 := by omega
  have eone : e=1 := by omega
  exact ⟨u9,a1,bzero,cone,eone,v9,by omega,by omega,by omega,zten,six⟩

#print axioms image5_fourth
#print axioms image6_fourth
#print axioms image7_fourth
#print axioms image8_third
#print axioms image9_third
#print axioms image10_third
#print axioms selected_three_cuts
#print axioms old_third7
#print axioms nine_forced
#print axioms third10_expression
#print axioms third11_lower
#print axioms third11_six_inverse
#print axioms selected
end W20ScalarT240.Terminal5TenThreeNineFuture
