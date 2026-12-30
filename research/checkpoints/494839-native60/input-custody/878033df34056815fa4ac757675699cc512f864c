import P196.W20ScalarT240.Terminal2ElevenFourThirteenAlgebra
import P196.W20ScalarT240.Terminal5TenSixLowFifthAlgebra

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (z t e : Nat) : Nat := (t+z/10)%10+(z+(t+e)/10)%10
def y4 (x f : Nat) : Nat := x%10+(x+f)%10
def r5 (y g : Nat) : Nat := (y+1)%10+1+(y+g)/10

theorem low_five_exit (l y : Nat) (hl : l≤1) (hy : y≤8) :
    (norm [7,10,6,5,y] l).2=0 := by
  change (y+(5+(6+(10+(7+l)/10)/10)/10)/10)/10=0
  have first : (7+l)/10=0 := by omega
  rw [first]
  change y/10=0
  omega

theorem good_eleven_exit (l r : Nat) (hl : l≤1)
    (hr : 10≤r) (hb : r≤18) :
    (norm [1,7,5,2,r] l).2=1 := by
  change (r+(2+(5+(7+(1+l)/10)/10)/10)/10)/10=1
  have first : (1+l)/10=0 := by omega
  rw [first]
  change r/10=1
  omega

theorem image2_six (p z t e : Nat) (hp : p=4 ∨ p=13)
    (hz : z=1 ∨ z=10) (ht : t≤18) (he : e≤1) :
    step 2 [3,9,11,p,z,t] e=[9,13,1,6,5,x3 z t e] := by
  have quotient : (t+e)/10=0 ∨ (t+e)/10=1 := by omega
  change [9,
    9+(3+(9+(11+(p+(z+(t+e)/10)/10)/10)/10)/10)%10,
    1+(9+(11+(p+(z+(t+e)/10)/10)/10)/10)%10,
    (p+1)%10+(11+(p+(z+(t+e)/10)/10)/10)%10,
    (z+(p+1)/10)%10+(p+(z+(t+e)/10)/10)%10,
    (t+(z+(p+1)/10)/10)%10+(z+(t+e)/10)%10]
      =[9,13,1,6,5,x3 z t e]
  rcases hp with rfl | rfl <;>
    rcases hz with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    simp only [hq,x3] <;> rfl

theorem image3_six (x f : Nat) (gate : (x+f)/10=1) :
    step 3 [9,13,1,6,5,x] f=[0,7,3,12,11,y4 x f] := by
  change [0+(9+(13+(1+(6+(5+(x+f)/10)/10)/10)/10)/10)%10,
    4+(13+(1+(6+(5+(x+f)/10)/10)/10)/10)%10,
    2+(1+(6+(5+(x+f)/10)/10)/10)%10,
    6+(6+(5+(x+f)/10)/10)%10,
    5+(5+(x+f)/10)%10,
    x%10+(x+f)%10]=[0,7,3,12,11,y4 x f]
  simp only [gate,y4] <;> rfl

theorem image4_six (y g : Nat) (hy : y≤18) (hg : g≤1) :
    step 4 [0,7,3,12,11,y] g=[7,10,6,5,r5 y g] := by
  have quotient : (y+g)/10=0 ∨ (y+g)/10=1 := by omega
  change [7+(0+(7+(3+(12+(11+(y+g)/10)/10)/10)/10)/10)%10,
    3+(7+(3+(12+(11+(y+g)/10)/10)/10)/10)%10,
    2+(3+(12+(11+(y+g)/10)/10)/10)%10,
    2+(12+(11+(y+g)/10)/10)%10,
    (y+1)%10+(11+(y+g)/10)%10]=[7,10,6,5,r5 y g]
  rcases quotient with hq | hq <;> simp only [hq,r5] <;> rfl

theorem first_bound (z t e : Nat) (hz : z=1 ∨ z=10)
    (ht : t≤18) (he : e≤1) : x3 z t e≤11 := by
  have quotient : (t+e)/10≤1 := by omega
  rcases hz with rfl | rfl
  · change t%10+(1+(t+e)/10)%10≤11
    have digit : (1+(t+e)/10)%10=1+(t+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [digit]
    omega
  · change (t+1)%10+(10+(t+e)/10)%10≤11
    have digit : (10+(t+e)/10)%10=(t+e)/10 := by
      have cutCases : (t+e)/10=0 ∨ (t+e)/10=1 := by omega
      rcases cutCases with h | h <;> rw [h]
    rw [digit]
    omega

theorem middle_selected (x f g : Nat) (hx : x≤11)
    (hf : f≤1) (hg : g≤1) (gate : (x+f)/10=1)
    (values : r5 (y4 x f) g=4 ∨ r5 (y4 x f) g=8) :
    x=11 ∧ f=0 ∧ y4 x f=2 ∧ r5 (y4 x f) g=4 ∧
      (y4 x f+g)/10=0 := by
  have xs : x=9 ∨ x=10 ∨ x=11 := by omega
  have fs : f=0 ∨ f=1 := by omega
  have q0 : g/10=0 := by omega
  have q1 : (1+g)/10=0 := by omega
  have q2 : (2+g)/10=0 := by omega
  have q3 : (3+g)/10=0 := by omega
  have q9 : (9+g)/10=g := by omega
  rcases xs with rfl | rfl | rfl <;>
    rcases fs with rfl | rfl <;>
    simp [y4,r5,q0,q1,q2,q3,q9] at gate values ⊢ <;> omega

theorem source_selected (z t e f g : Nat)
    (hz : z=1 ∨ z=10) (ht : t≤18)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (gate : (x3 z t e+f)/10=1)
    (values : r5 (y4 (x3 z t e) f) g=4 ∨
      r5 (y4 (x3 z t e) f) g=8) :
    z=1 ∧ t=9 ∧ e=1 ∧ f=0 ∧
      x3 z t e=11 ∧ y4 (x3 z t e) f=2 ∧
      r5 (y4 (x3 z t e) f) g=4 ∧
      (t+e)/10=1 ∧ (y4 (x3 z t e) f+g)/10=0 := by
  have picked := middle_selected (x3 z t e) f g
    (first_bound z t e hz ht he) hf hg gate values
  have source : z=1 ∧ t=9 ∧ e=1 := by
    have target := picked.1
    have quotient : (t+e)/10≤1 := by omega
    rcases hz with h | h
    · rw [h] at target
      change t%10+(1+(t+e)/10)%10=11 at target
      have digit : (1+(t+e)/10)%10=1+(t+e)/10 :=
        Nat.mod_eq_of_lt (by omega)
      rw [digit] at target
      have remainder : t%10=9 := by omega
      have high : (t+e)/10=1 := by omega
      have sourceNine : t=9 := by omega
      exact ⟨h,sourceNine,by omega⟩
    · rw [h] at target
      change (t+1)%10+(10+(t+e)/10)%10=11 at target
      have digit : (10+(t+e)/10)%10=(t+e)/10 := by
        have cutCases : (t+e)/10=0 ∨ (t+e)/10=1 := by omega
        rcases cutCases with hq | hq <;> rw [hq]
      rw [digit] at target
      omega
  exact ⟨source.1,source.2.1,source.2.2,picked.2.1,
    picked.1,picked.2.2.1,picked.2.2.2.1,by omega,picked.2.2.2.2⟩

#print axioms low_five_exit
#print axioms good_eleven_exit
#print axioms image2_six
#print axioms image3_six
#print axioms image4_six
#print axioms first_bound
#print axioms middle_selected
#print axioms source_selected
end W20ScalarT240.Terminal2ElevenFourThirteenLowSixth
