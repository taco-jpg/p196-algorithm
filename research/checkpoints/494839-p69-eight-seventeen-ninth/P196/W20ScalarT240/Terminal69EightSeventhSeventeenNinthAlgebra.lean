import P196.W20ScalarT240.Terminal69EightSeventhSeventeenSourceAlgebra

namespace W20ScalarT240.Terminal69EightSeventhSeventeenNinth
open Terminal76Boundary Terminal69EightSeventhSeventeenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth69_low (n c : Nat) : Nat := n%10+(8+(n+c)/10)%10
def tenth68_one (z g : Nat) : Nat := (z+1)%10+(z+g)%10
def ninth69_one (p h : Nat) : Nat := p%10+(1+(p+h)/10)%10
def ninth70 (x a : Nat) : Nat := x%10+(x+a)%10
def ninth71 (y b : Nat) : Nat := (y+1)%10+(9+(y+b)/10)%10
def ninth72 (z c : Nat) : Nat := z%10+(z+c)%10
def eighth73 (w d : Nat) : Nat := (w+1)%10+(17+(w+d)/10)%10
def eighth74 (t e : Nat) : Nat := (t+1)%10+(t+e)%10
def eighth75 (u f : Nat) : Nat := (u+1)%10+(13+(u+f)/10)%10

theorem image66_ninth_three (p t r d : Nat) (hp : p=1 ∨ p=10)
    (ht : t=2 ∨ t=11) :
    (step 66 [11,15,4,5,9,18,p,t,r] d).getD 8 0=ninth67 t r d := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

theorem image67_ninth_three (m b : Nat) :
    (step 67 [11,8,10,9,15,8,10,3,m] b).getD 8 0=ninth68 m b := by
  change (m+0)%10+(m+b)%10=m%10+(m+b)%10
  rw [Nat.add_zero]

theorem image68_eighth_low (n c : Nat) :
    (step 68 [3,18,1,0,11,18,0,8,n] c).getD 7 0=eighth69_low n c := by
  change (n+0)%10+(8+(n+c)/10)%10=n%10+(8+(n+c)/10)%10
  rw [Nat.add_zero]

theorem image66_tenth_three (p t r u f : Nat) (hp : p=1 ∨ p=10)
    (ht : t=2 ∨ t=11) :
    (step 66 [11,15,4,5,9,18,p,t,r,u] f).getD 9 0=tenth67 t r u f := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

theorem image67_tenth_one (z g : Nat) :
    (step 67 [11,8,10,9,15,8,10,3,10,z] g).getD 9 0=tenth68_one z g := by
  rfl

theorem image68_ninth_one (p h : Nat) :
    (step 68 [3,18,1,0,11,18,0,8,1,p] h).getD 8 0=ninth69_one p h := by
  change (p+0)%10+(1+(p+h)/10)%10=p%10+(1+(p+h)/10)%10
  rw [Nat.add_zero]

theorem image69_ninth (x a : Nat) :
    (step 69 [12,10,1,2,11,9,8,9,x] a).getD 8 0=ninth70 x a := by
  change (x+0)%10+(x+a)%10=x%10+(x+a)%10
  rw [Nat.add_zero]

theorem image70_ninth (y b : Nat) :
    (step 70 [5,1,3,5,2,9,18,9,y] b).getD 8 0=ninth71 y b := by
  rfl

theorem image71_ninth (z c : Nat) :
    (step 71 [13,6,4,8,7,12,8,8,z] c).getD 8 0=ninth72 z c := by
  change (z+0)%10+(z+c)%10=z%10+(z+c)%10
  rw [Nat.add_zero]

theorem image72_eighth (w d : Nat) :
    (step 72 [7,13,8,16,15,4,17,17,w] d).getD 7 0=eighth73 w d := by
  rfl

theorem image73_eighth (t e : Nat) :
    (step 73 [11,12,15,13,10,12,16,t] e).getD 7 0=eighth74 t e := by
  rfl

theorem image74_eighth (u f : Nat) :
    (step 74 [4,6,12,8,2,6,13,u] f).getD 7 0=eighth75 u f := by
  rfl

theorem eighth66_three (p t a : Nat) (hp : p=1 ∨ p=10)
    (ht : t≤18) (ha : a≤1) (image : 3=eighth67 p t a) :
    t=2 ∨ t=11 := by
  have quotient : (t+a)/10=0 ∨ (t+a)/10=1 := by omega
  unfold eighth67 at image
  rcases hp with rfl | rfl
  · rcases quotient with q | q
    · rw [q] at image
      change 3=(t+0)%10+1 at image
      rw [Nat.add_zero] at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 3=(t+0)%10+2 at image
      rw [Nat.add_zero] at image
      exact Or.inr (by omega)
  · rcases quotient with q | q
    · rw [q] at image
      change 3=(t+1)%10+0 at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 3=(t+1)%10+1 at image
      exact Or.inr (by omega)

theorem ninth67_small (t r d : Nat) (ht : t=2 ∨ t=11)
    (hr : r≤18) (hd : d≤1) : ninth67 t r d≤12 := by
  have quotient : (r+d)/10=0 ∨ (r+d)/10=1 := by omega
  unfold ninth67
  rcases ht with rfl | rfl <;> rcases quotient with q | q <;>
    rw [q] <;> omega

theorem ninth_three_forced (m b n c v : Nat)
    (hm : m≤12) (hb : b≤1) (hc : c≤1)
    (gate67 : (m+b)/10=1)
    (image67 : n=ninth68 m b)
    (image68 : v=eighth69_low n c) (values69 : v=9 ∨ v=14) :
    m=10 ∧ b=1 ∧ n=1 ∧ v=9 ∧ (n+c)/10=0 := by
  have mlower : 9≤m := by omega
  by_cases nine : m=9
  · have bone : b=1 := by omega
    have nnine : n=9 := by simpa only [ninth68,nine,bone] using image67
    have quotient : (n+c)/10=0 ∨ (n+c)/10=1 := by omega
    unfold eighth69_low at image68
    rcases quotient with q | q <;> rw [q,nnine] at image68 <;> omega
  · have mlower10 : 10≤m := by omega
    have remM : m%10=m-10 := by omega
    have remMB : (m+b)%10=m+b-10 := by omega
    have normal : n=2*m+b-20 := by
      unfold ninth68 at image67
      rw [remM,remMB] at image67
      omega
    have nsmall : n≤5 := by omega
    have quotient : (n+c)/10=0 := by omega
    have residue : n%10=n := Nat.mod_eq_of_lt (by omega)
    unfold eighth69_low at image68
    rw [quotient,residue] at image68
    change v=n+8 at image68
    exact ⟨by omega,by omega,by omega,by omega,quotient⟩

theorem earlier66_values (t r d : Nat) (ht : t=2 ∨ t=11)
    (hr : r≤18) (hd : d≤1) (image : 10=ninth67 t r d) :
    r=8 ∨ r=17 := by
  have quotient : (r+d)/10=0 ∨ (r+d)/10=1 := by omega
  unfold ninth67 at image
  rcases ht with rfl | rfl
  · change 10=(r+0)%10+(2+(r+d)/10)%10 at image
    rw [Nat.add_zero] at image
    rcases quotient with q | q
    · rw [q] at image
      change 10=r%10+2 at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 10=r%10+3 at image
      exact Or.inr (by omega)
  · change 10=(r+1)%10+(11+(r+d)/10)%10 at image
    rcases quotient with q | q
    · rw [q] at image
      change 10=(r+1)%10+1 at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 10=(r+1)%10+2 at image
      exact Or.inr (by omega)

theorem scalar66_67_disjoint (base r : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hr : r=8 ∨ r=17)
    (tail66 : r=scalar (base+66)) (tail67 : 10=scalar (base+67)) : False := by
  rcases hb with rfl | rfl | rfl
  · change 10=16 at tail67
    omega
  · change r=14 at tail66
    omega
  · change 10=4 at tail67
    omega

theorem ninth69_one_upper (p h : Nat) (hp : p≤18) (hh : h≤1) :
    ninth69_one p h≤11 := by
  have quotient : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
  unfold ninth69_one
  rcases quotient with q | q <;> rw [q] <;> omega

theorem normal_one_small (x a y : Nat) (hx : x≤11) (ha : a≤1)
    (gate : (x+a)/10=1) (image : y=ninth70 x a) :
    y=9 ∨ y≤3 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have one : a=1 := by omega
    rw [nine,one] at image
    change y=9 at image
    exact Or.inl image
  · have xlower : 10≤x := by omega
    have rx : x%10=x-10 := by omega
    have ra : (x+a)%10=x+a-10 := by omega
    unfold ninth70 at image
    rw [rx,ra] at image
    exact Or.inr (by omega)

theorem shifted_zero_small (y b z : Nat) (hy : y=9 ∨ y≤3)
    (gate : (y+b)/10=0) (image : z=ninth71 y b) :
    9≤z ∧ z≤13 := by
  unfold ninth71 at image
  rw [gate] at image
  change z=(y+1)%10+9 at image
  rcases hy with nine | small
  · rw [nine] at image
    change z=9 at image
    omega
  · have r : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    rw [r] at image
    omega

theorem normal_one_middle (z c w : Nat) (hz0 : 9≤z) (hz1 : z≤13)
    (hc : c≤1) (gate : (z+c)/10=1) (image : w=ninth72 z c) :
    w≤9 := by
  by_cases nine : z=9
  · have one : c=1 := by omega
    rw [nine,one] at image
    change w=9 at image
    omega
  · have zl : 10≤z := by omega
    have rz : z%10=z-10 := by omega
    have rc : (z+c)%10=z+c-10 := by omega
    unfold ninth72 at image
    rw [rz,rc] at image
    omega

theorem moving_eighth_lower (w d : Nat) (hw : w≤9) (hd : d≤1) :
    7≤eighth73 w d := by
  have quotient : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  unfold eighth73
  rcases quotient with q | q <;> rw [q] <;> omega

theorem late_eighth_forces_nine (t e u f v g : Nat)
    (ht : 7≤t) (he : e≤1) (hf : f≤1)
    (gate73 : (t+e)/10=0)
    (image73 : u=eighth74 t e) (image74 : v=eighth75 u f)
    (gate75 : (v+g)/10=0) : t=9 ∧ e=0 := by
  have tupper : t≤9 := by omega
  by_cases nine : t=9
  · exact ⟨nine,by omega⟩
  · have small : t≤8 := by omega
    have rt : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    have re : (t+e)%10=t+e := Nat.mod_eq_of_lt (by omega)
    have ui : u=2*t+1+e := by
      unfold eighth74 at image73
      rw [rt,re] at image73
      omega
    have ul : 15≤u := by omega
    have uu : u≤18 := by omega
    have quotient : (u+f)/10=1 := by omega
    have residue : (u+1)%10=u-9 := by omega
    unfold eighth75 at image74
    rw [quotient,residue] at image74
    change v=u-9+4 at image74
    omega

theorem moving_nine_inverse (w d : Nat) (hw : w≤9) (hd : d≤1)
    (image : 9=eighth73 w d) : w=1 := by
  by_cases nine : w=9
  · have quotient : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
    unfold eighth73 at image
    rcases quotient with q | q
    · rw [q,nine] at image
      change 9=7 at image
      omega
    · rw [q,nine] at image
      change 9=8 at image
      omega
  · have small : w≤8 := by omega
    have quotient : (w+d)/10=0 := by omega
    have residue : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    unfold eighth73 at image
    rw [quotient,residue] at image
    change 9=w+1+7 at image
    omega

theorem normal_one_inverse (z c : Nat) (hz0 : 9≤z) (hz1 : z≤13)
    (hc : c≤1) (gate : (z+c)/10=1) (image : 1=ninth72 z c) :
    z=10 ∧ c=1 := by
  by_cases nine : z=9
  · have one : c=1 := by omega
    rw [nine,one] at image
    change 1=9 at image
    omega
  · have zl : 10≤z := by omega
    have rz : z%10=z-10 := by omega
    have rc : (z+c)%10=z+c-10 := by omega
    unfold ninth72 at image
    rw [rz,rc] at image
    exact ⟨by omega,by omega⟩

theorem normal_zero_inverse (x a : Nat) (hx : x≤11) (ha : a≤1)
    (gate : (x+a)/10=1) (image : 0=ninth70 x a) :
    x=10 ∧ a=0 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have one : a=1 := by omega
    rw [nine,one] at image
    change 0=9 at image
    omega
  · have xl : 10≤x := by omega
    have rx : x%10=x-10 := by omega
    have ra : (x+a)%10=x+a-10 := by omega
    unfold ninth70 at image
    rw [rx,ra] at image
    exact ⟨by omega,by omega⟩

theorem future_ninth_values
    (x a y b z c w d t e u f v g : Nat)
    (hx : x≤11) (ha : a≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (gate69 : (x+a)/10=1) (gate70 : (y+b)/10=0)
    (gate71 : (z+c)/10=1) (gate73 : (t+e)/10=0) (gate75 : (v+g)/10=0)
    (image69 : y=ninth70 x a) (image70 : z=ninth71 y b)
    (image71 : w=ninth72 z c) (image72 : t=eighth73 w d)
    (image73 : u=eighth74 t e) (image74 : v=eighth75 u f) :
    x=10 ∧ a=0 ∧ y=0 ∧ z=10 ∧ c=1 ∧ w=1 ∧ t=9 ∧ e=0 ∧ u=9 := by
  have yvalues := normal_one_small x a y hx ha gate69 image69
  have zbound := shifted_zero_small y b z yvalues gate70 image70
  have wbound := normal_one_middle z c w zbound.1 zbound.2 hc gate71 image71
  have tlower : 7≤t := by
    rw [image72]
    exact moving_eighth_lower w d wbound hd
  have tnine := late_eighth_forces_nine t e u f v g tlower he hf
    gate73 image73 image74 gate75
  have wone := moving_nine_inverse w d wbound hd (tnine.1.symm.trans image72)
  have zten := normal_one_inverse z c zbound.1 zbound.2 hc gate71
    (wone.symm.trans image71)
  have yzero : y=0 := by
    unfold ninth71 at image70
    rw [gate70] at image70
    change z=(y+1)%10+9 at image70
    rcases yvalues with nine | small
    · rw [nine] at image70
      change z=9 at image70
      omega
    · have residue : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      rw [residue] at image70
      omega
  have xten := normal_zero_inverse x a hx ha gate69 (yzero.symm.trans image69)
  have unine : u=9 := by
    rw [tnine.1,tnine.2] at image73
    exact image73
  exact ⟨xten.1,xten.2,yzero,zten.1,zten.2,wone,tnine.1,tnine.2,unine⟩

theorem ninth69_ten_inverse (p h : Nat) (hp : p≤18) (hh : h≤1)
    (image : 10=ninth69_one p h) : (p=9 ∧ h=0) ∨ p=18 := by
  by_cases small : p<10
  · have residue : p%10=p := Nat.mod_eq_of_lt small
    have quotient : (p+h)/10=0 ∨ (p+h)/10=1 := by omega
    unfold ninth69_one at image
    rw [residue] at image
    rcases quotient with q | q
    · rw [q] at image
      change 10=p+1 at image
      exact Or.inl ⟨by omega,by omega⟩
    · rw [q] at image
      change 10=p+2 at image
      omega
  · have quotient : (p+h)/10=1 := by omega
    have residue : p%10=p-10 := by omega
    unfold ninth69_one at image
    rw [quotient,residue] at image
    change 10=p-10+2 at image
    exact Or.inr (by omega)

theorem tenth_preimages (z g p h : Nat)
    (hz : z≤18) (hg : g≤1) (hp : p≤18) (hh : h≤1)
    (gate : (z+g)/10=1) (image67 : p=tenth68_one z g)
    (image68 : 10=ninth69_one p h) :
    (z=14 ∧ g=0 ∧ p=9 ∧ h=0) ∨ (z=18 ∧ g=1 ∧ p=18) := by
  have pvalues := ninth69_ten_inverse p h hp hh image68
  have lower : 9≤z := by omega
  by_cases nine : z=9
  · have gone : g=1 := by omega
    rw [nine,gone] at image67
    change p=0 at image67
    omega
  · have zl : 10≤z := by omega
    have rz : (z+1)%10=z-9 := by omega
    have rg : (z+g)%10=z+g-10 := by omega
    unfold tenth68_one at image67
    rw [rz,rg] at image67
    rcases pvalues with first | last
    · exact Or.inl ⟨by omega,by omega,first.1,first.2⟩
    · exact Or.inr ⟨by omega,by omega,last⟩

theorem tenth18_predecessor (t r d u f : Nat)
    (ht : t=2 ∨ t=11) (hr : r=8 ∨ r=17)
    (hu : u≤18) (hd : d≤1) (hf : f≤1)
    (link : d=(u+f)/10) (image : 18=tenth67 t r u f) :
    r=8 ∧ u=9 ∧ d=1 ∧ f=1 := by
  have dcases : d=0 ∨ d=1 := by omega
  unfold tenth67 at image
  rw [←link] at image
  rcases hr with eight | seventeen
  · have low : (r+t/10)/10=0 := by
      rw [eight]
      rcases ht with rfl | rfl <;> decide
    rw [low,eight,Nat.add_zero] at image
    rcases dcases with zero | one
    · rw [zero] at image
      change 18=u%10+8 at image
      omega
    · rw [one] at image
      change 18=u%10+9 at image
      exact ⟨eight,by omega,one,by omega⟩
  · have low : (r+t/10)/10=1 := by
      rw [seventeen]
      rcases ht with rfl | rfl <;> decide
    rw [low,seventeen] at image
    rcases dcases with zero | one
    · rw [zero] at image
      change 18=(u+1)%10+7 at image
      omega
    · rw [one] at image
      change 18=(u+1)%10+8 at image
      omega

theorem low66_tenth (p t l : Nat) (hp : p=1 ∨ p=10)
    (ht : t=2 ∨ t=11) (hl : l≤1) :
    (norm [11,15,4,5,9,18,p,t,8,9] l).2=0 := by
  have lcases : l=0 ∨ l=1 := by omega
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases lcases with rfl | rfl <;> rfl

#print axioms image66_ninth_three
#print axioms image67_ninth_three
#print axioms image68_eighth_low
#print axioms image66_tenth_three
#print axioms image67_tenth_one
#print axioms image68_ninth_one
#print axioms image69_ninth
#print axioms image70_ninth
#print axioms image71_ninth
#print axioms image72_eighth
#print axioms image73_eighth
#print axioms image74_eighth
#print axioms eighth66_three
#print axioms ninth67_small
#print axioms ninth_three_forced
#print axioms earlier66_values
#print axioms scalar66_67_disjoint
#print axioms ninth69_one_upper
#print axioms normal_one_small
#print axioms shifted_zero_small
#print axioms normal_one_middle
#print axioms moving_eighth_lower
#print axioms late_eighth_forces_nine
#print axioms moving_nine_inverse
#print axioms normal_one_inverse
#print axioms normal_zero_inverse
#print axioms future_ninth_values
#print axioms ninth69_ten_inverse
#print axioms tenth_preimages
#print axioms tenth18_predecessor
#print axioms low66_tenth
end W20ScalarT240.Terminal69EightSeventhSeventeenNinth
