import P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureAlgebra

namespace W20ScalarT240.Terminal69EightSeventhSeventeenSource
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth67 (p t a : Nat) : Nat :=
  (t+(p+1)/10)%10+(p+(t+a)/10)%10
def ninth67 (t r d : Nat) : Nat :=
  (r+t/10)%10+(t+(r+d)/10)%10
def ninth68 (m b : Nat) : Nat := m%10+(m+b)%10
def eighth69 (n c : Nat) : Nat := (n+1)%10+(17+(n+c)/10)%10
def tenth67 (t r u f : Nat) : Nat :=
  (u+(r+t/10)/10)%10+(r+(u+f)/10)%10
def tenth68 (z g : Nat) : Nat := z%10+(z+g)%10
def ninth69 (p h : Nat) : Nat := (p+1)%10+(15+(p+h)/10)%10

theorem image66_eighth (p t a : Nat) (hp : p=1 ∨ p=10) :
    (step 66 [11,15,4,5,9,18,p,t] a).getD 7 0=eighth67 p t a := by
  rcases hp with rfl | rfl <;> rfl

theorem image66_ninth (p t r d : Nat) (hp : p=1 ∨ p=10)
    (ht : t=7 ∨ t=16) :
    (step 66 [11,15,4,5,9,18,p,t,r] d).getD 8 0=ninth67 t r d := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

theorem image67_ninth (m b : Nat) :
    (step 67 [11,8,10,9,15,8,10,8,m] b).getD 8 0=ninth68 m b := by
  change (m+0)%10+(m+b)%10=m%10+(m+b)%10
  rw [Nat.add_zero]

theorem image68_eighth (n c : Nat) :
    (step 68 [3,18,1,0,11,18,0,17,n] c).getD 7 0=eighth69 n c := by
  rfl

theorem image66_tenth (p t r u f : Nat) (hp : p=1 ∨ p=10)
    (ht : t=7 ∨ t=16) :
    (step 66 [11,15,4,5,9,18,p,t,r,u] f).getD 9 0=tenth67 t r u f := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

theorem image67_tenth (z g : Nat) :
    (step 67 [11,8,10,9,15,8,10,8,7,z] g).getD 9 0=tenth68 z g := by
  change (z+0)%10+(z+g)%10=z%10+(z+g)%10
  rw [Nat.add_zero]

theorem image68_ninth (p h : Nat) :
    (step 68 [3,18,1,0,11,18,0,17,15,p] h).getD 8 0=ninth69 p h := by
  rfl

theorem eighth66_values (p t a : Nat)
    (hp : p=1 ∨ p=10) (ht : t≤18) (ha : a≤1)
    (image : 8=eighth67 p t a) : t=7 ∨ t=16 := by
  have quotient : (t+a)/10=0 ∨ (t+a)/10=1 := by omega
  unfold eighth67 at image
  rcases hp with rfl | rfl
  · rcases quotient with q | q
    · rw [q] at image
      change 8=(t+0)%10+1 at image
      rw [Nat.add_zero] at image
      have small : t<10 := by omega
      rw [Nat.mod_eq_of_lt small] at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 8=(t+0)%10+2 at image
      rw [Nat.add_zero] at image
      exact Or.inr (by omega)
  · rcases quotient with q | q
    · rw [q] at image
      change 8=(t+1)%10+0 at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 8=(t+1)%10+1 at image
      exact Or.inr (by omega)

theorem ninth67_lower (t r d : Nat)
    (ht : t=7 ∨ t=16) (hr : r≤18) (hd : d≤1) :
    6≤ninth67 t r d := by
  have quotient : (r+d)/10=0 ∨ (r+d)/10=1 := by omega
  unfold ninth67
  rcases ht with rfl | rfl <;> rcases quotient with q | q <;>
    rw [q] <;> omega

theorem normal_zero_value (m b n : Nat) (gate : (m+b)/10=0)
    (image : n=ninth68 m b) : n=2*m+b := by
  have small : m<10 := by omega
  have sum_small : m+b<10 := by omega
  unfold ninth68 at image
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sum_small] at image
  omega

theorem ninth68_forced (t r d m b n c v : Nat)
    (ht : t=7 ∨ t=16) (hr : r≤18) (hd : d≤1) (hb : b≤1)
    (hn : n≤18) (hc : c≤1)
    (image66 : m=ninth67 t r d) (gate67 : (m+b)/10=0)
    (image67 : n=ninth68 m b) (image68 : v=eighth69 n c)
    (values69 : v=9 ∨ v=14) :
    m=7 ∧ b=1 ∧ n=15 ∧ v=14 := by
  have lower : 6≤m := by
    rw [image66]
    exact ninth67_lower t r d ht hr hd
  have normal : n=2*m+b := normal_zero_value m b n gate67 image67
  have nlower : 12≤n := by omega
  have quotient : (n+c)/10=1 := by omega
  have residue : (n+1)%10=n-9 := by omega
  unfold eighth69 at image68
  rw [quotient,residue] at image68
  change v=n-9+8 at image68
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem ninth67_seven_inverse (t r d : Nat)
    (ht : t=7 ∨ t=16) (hr : r≤18) (hd : d≤1)
    (image : 7=ninth67 t r d) :
    r=0 ∨ (t=16 ∧ r=9 ∧ d=1) := by
  have quotient : (r+d)/10=0 ∨ (r+d)/10=1 := by omega
  unfold ninth67 at image
  rcases ht with rfl | rfl
  · change 7=(r+0)%10+(7+(r+d)/10)%10 at image
    rw [Nat.add_zero] at image
    rcases quotient with q | q
    · rw [q] at image
      change 7=r%10+7 at image
      have small : r<10 := by omega
      rw [Nat.mod_eq_of_lt small] at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 7=r%10+8 at image
      omega
  · change 7=(r+1)%10+(16+(r+d)/10)%10 at image
    rcases quotient with q | q
    · rw [q] at image
      change 7=(r+1)%10+6 at image
      exact Or.inl (by omega)
    · rw [q] at image
      change 7=(r+1)%10+7 at image
      exact Or.inr ⟨rfl,by omega,by omega⟩

theorem scalar67_seven_disjoint (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    7≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem tenth67_upper (t r d u f : Nat)
    (ht : t=7 ∨ t=16) (hd : d≤1)
    (earlier : r=0 ∨ (t=16 ∧ r=9 ∧ d=1))
    (link66 : d=(u+f)/10) :
    tenth67 t r u f≤10 := by
  unfold tenth67
  rw [←link66]
  rcases earlier with zero | ⟨sixteen,nine,one⟩
  · have low : (r+t/10)/10=0 := by
      rw [zero]
      rcases ht with rfl | rfl <;> decide
    rw [low,zero]
    simp only [Nat.add_zero,Nat.zero_add]
    have small : d<10 := by omega
    rw [Nat.mod_eq_of_lt small]
    have residue := Nat.mod_lt u (by decide : 0<10)
    omega
  · rw [sixteen,nine,one]
    change (u+1)%10+0≤10
    have residue := Nat.mod_lt (u+1) (by decide : 0<10)
    omega

theorem tenth68_values (z g p : Nat)
    (hz : z≤10) (hg : g≤1) (gate67 : (z+g)/10=1)
    (image67 : p=tenth68 z g) : p=0 ∨ p=1 ∨ p=9 := by
  have zvalues : z=9 ∨ z=10 := by omega
  rcases zvalues with rfl | rfl
  · have one : g=1 := by omega
    rw [one] at image67
    change p=9 at image67
    exact Or.inr (Or.inr image67)
  · have gcases : g=0 ∨ g=1 := by omega
    rcases gcases with rfl | rfl
    · change p=0 at image67
      exact Or.inl image67
    · change p=1 at image67
      exact Or.inr (Or.inl image67)

theorem ninth69_upper (p h : Nat)
    (hp : p=0 ∨ p=1 ∨ p=9) (hh : h≤1) :
    ninth69 p h≤7 := by
  have hcases : h=0 ∨ h=1 := by omega
  rcases hp with rfl | rfl | rfl <;>
    rcases hcases with rfl | rfl <;> decide

theorem tenth_columns_impossible (t r d u f z g p h x j : Nat)
    (ht : t=7 ∨ t=16) (hd : d≤1) (hg : g≤1) (hh : h≤1) (hj : j≤1)
    (earlier : r=0 ∨ (t=16 ∧ r=9 ∧ d=1))
    (link66 : d=(u+f)/10)
    (image66 : z=tenth67 t r u f)
    (gate67 : (z+g)/10=1)
    (image67 : p=tenth68 z g)
    (image68 : x=ninth69 p h)
    (gate69 : (x+j)/10=1) : False := by
  have upper67 : z≤10 := by
    rw [image66]
    exact tenth67_upper t r d u f ht hd earlier link66
  have pvalues := tenth68_values z g p upper67 hg gate67 image67
  have upper69 : x≤7 := by
    rw [image68]
    exact ninth69_upper p h pvalues hh
  omega

#print axioms image66_eighth
#print axioms image66_ninth
#print axioms image67_ninth
#print axioms image68_eighth
#print axioms image66_tenth
#print axioms image67_tenth
#print axioms image68_ninth
#print axioms eighth66_values
#print axioms ninth67_lower
#print axioms normal_zero_value
#print axioms ninth68_forced
#print axioms ninth67_seven_inverse
#print axioms scalar67_seven_disjoint
#print axioms tenth67_upper
#print axioms tenth68_values
#print axioms ninth69_upper
#print axioms tenth_columns_impossible
end W20ScalarT240.Terminal69EightSeventhSeventeenSource
