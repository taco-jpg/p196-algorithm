import P196.W20ScalarT240.Terminal69EightSeventhSeventeenNinthAlgebra

namespace W20ScalarT240.Terminal69EightSeventhEleventhClosed
open Terminal76Boundary Terminal69EightSeventhSeventeenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eleventh67 (t r u v f : Nat) : Nat :=
  (v+(u+(r+t/10)/10)/10)%10+(u+(v+f)/10)%10
def eleventh68 (z g : Nat) : Nat := (z+1)%10+(z+g)%10
def tenth69 (y h : Nat) : Nat := y%10+(9+(y+h)/10)%10

theorem image66_eleventh (p t r u v f : Nat)
    (hp : p=1 ∨ p=10) (ht : t=2 ∨ t=11) :
    (step 66 [11,15,4,5,9,18,p,t,r,u,v] f).getD 10 0=eleventh67 t r u v f := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl

theorem image67_eleventh (z g : Nat) :
    (step 67 [11,8,10,9,15,8,10,3,10,14,z] g).getD 10 0=eleventh68 z g := by
  rfl

theorem image68_tenth (y h : Nat) :
    (step 68 [3,18,1,0,11,18,0,8,1,9,y] h).getD 9 0=tenth69 y h := by
  change (y+0)%10+(9+(y+h)/10)%10=y%10+(9+(y+h)/10)%10
  rw [Nat.add_zero]

theorem source66_tenth_values (t r u f : Nat)
    (ht : t=2 ∨ t=11) (hr : r=8 ∨ r=17) (hu : u≤18) (hf : f≤1)
    (image : 14=tenth67 t r u f) : u=6 ∨ u=15 := by
  have quotient : (u+f)/10=0 ∨ (u+f)/10=1 := by omega
  unfold tenth67 at image
  rcases hr with eight | seventeen
  · have low : (r+t/10)/10=0 := by
      rw [eight]
      rcases ht with rfl | rfl <;> decide
    rw [low,eight,Nat.add_zero] at image
    rcases quotient with zero | one
    · rw [zero] at image
      change 14=u%10+8 at image
      exact Or.inl (by omega)
    · rw [one] at image
      change 14=u%10+9 at image
      exact Or.inr (by omega)
  · have low : (r+t/10)/10=1 := by
      rw [seventeen]
      rcases ht with rfl | rfl <;> decide
    rw [low,seventeen] at image
    rcases quotient with zero | one
    · rw [zero] at image
      change 14=(u+1)%10+7 at image
      exact Or.inl (by omega)
    · rw [one] at image
      change 14=(u+1)%10+8 at image
      exact Or.inr (by omega)

theorem eleventh67_lower (t r u v f : Nat)
    (hu : u=6 ∨ u=15) (hv : v≤18) (hf : f≤1) :
    5≤eleventh67 t r u v f := by
  have quotient : (v+f)/10=0 ∨ (v+f)/10=1 := by omega
  unfold eleventh67
  rcases hu with rfl | rfl <;> rcases quotient with q | q <;>
    rw [q] <;> omega

theorem two_zero_gates (z g y h : Nat)
    (lower : 5≤z) (hg : g≤1)
    (gate67 : (z+g)/10=0) (gate68 : (y+h)/10=0)
    (image67 : y=eleventh68 z g) : z=9 ∧ g=0 ∧ y=9 ∧ h=0 := by
  have upper : z≤9 := by omega
  by_cases nine : z=9
  · have zero : g=0 := by omega
    rw [nine,zero] at image67
    change y=9 at image67
    exact ⟨nine,zero,image67,by omega⟩
  · have small : z≤8 := by omega
    have rz : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have rg : (z+g)%10=z+g := Nat.mod_eq_of_lt (by omega)
    unfold eleventh68 at image67
    rw [rz,rg] at image67
    omega

theorem scalar67_fourteen_disjoint (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : 14≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem eleventh_columns_impossible (t r u v f z g y h x j : Nat)
    (hu : u=6 ∨ u=15) (hv : v≤18) (hf : f≤1) (hg : g≤1)
    (image66 : z=eleventh67 t r u v f)
    (gate67 : (z+g)/10=0) (image67 : y=eleventh68 z g)
    (gate68 : (y+h)/10=0) (image68 : x=tenth69 y h)
    (gate69 : (x+j)/10=0) : False := by
  have lower : 5≤z := by
    rw [image66]
    exact eleventh67_lower t r u v f hu hv hf
  have forced := two_zero_gates z g y h lower hg gate67 gate68 image67
  rw [forced.2.2.1,forced.2.2.2] at image68
  change x=18 at image68
  omega

#print axioms image66_eleventh
#print axioms image67_eleventh
#print axioms image68_tenth
#print axioms source66_tenth_values
#print axioms eleventh67_lower
#print axioms two_zero_gates
#print axioms scalar67_fourteen_disjoint
#print axioms eleventh_columns_impossible
end W20ScalarT240.Terminal69EightSeventhEleventhClosed
