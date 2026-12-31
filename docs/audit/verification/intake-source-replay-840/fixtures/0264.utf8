import P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13SixthAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenFour
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh12 (s j : Nat) : Nat := (s+1)%10+(s+j)%10
def sixth13 (t f : Nat) : Nat := t%10+(1+(t+f)/10)%10
def sixth14 (y a : Nat) : Nat := y%10+(y+a)%10
def sixth15 (r b : Nat) : Nat := r%10+(8+(r+b)/10)%10
def sixth16 (s c : Nat) : Nat := (s+1)%10+(s+c)%10
def fifth17 (t c d : Nat) : Nat :=
  (t+(11+c)/10)%10+(11+c+(t+d)/10)%10

theorem image11_seventh (s j : Nat) :
    (step 11 [1,7,5,2,11,10,s] j).getD 6 0=seventh12 s j := by
  rfl

theorem image12_sixth (t f : Nat) :
    (step 12 [3,14,10,5,3,1,t] f).getD 5 0=sixth13 t f := by
  rfl

theorem image13_sixth (y a : Nat) :
    (step 13 [8,6,6,8,4,y] a).getD 5 0=sixth14 y a := by
  rfl

theorem image14_sixth (r b : Nat) :
    (step 14 [17,12,12,16,8,r] b).getD 5 0=sixth15 r b := by
  rfl

theorem image15_sixth (s c : Nat) :
    (step 15 [8,11,6,10,15,s] c).getD 5 0=sixth16 s c := by
  rfl

theorem image16_fifth (t c d : Nat) :
    (step 16 [17,2,14,1,11+c,t] d).getD 4 0=fifth17 t c d := by
  rfl

theorem incoming_lower (s j t f y : Nat) (jb : j≤1) (fb : f≤1)
    (old11 : (s+j)/10=0)
    (timage : t=seventh12 s j) (yimage : y=sixth13 t f) :
    2≤y := by
  have sb : s≤9 := by omega
  have sum : s+j<10 := by omega
  have nonzero : 1≤t := by
    by_cases snine : s=9
    · have jzero : j=0 := by omega
      rw [snine,jzero] at timage
      have tnine : t=9 := timage
      omega
    · have first : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
      have second : (s+j)%10=s+j := Nat.mod_eq_of_lt sum
      unfold seventh12 at timage
      rw [first,second] at timage
      omega
  have tb : t≤18 := by
    unfold seventh12 at timage
    have first := Nat.mod_lt (s+1) (by decide : 0<10)
    have second := Nat.mod_lt (s+j) (by decide : 0<10)
    omega
  have quotient : (t+f)/10≤1 := by omega
  have outer : (1+(t+f)/10)%10=1+(t+f)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have yvalue : y=t%10+1+(t+f)/10 := by
    unfold sixth13 at yimage
    rw [outer] at yimage
    omega
  by_cases small : t<10
  · have remainder : t%10=t := Nat.mod_eq_of_lt small
    rw [remainder] at yvalue
    omega
  · have quotient_one : (t+f)/10=1 := by omega
    rw [quotient_one] at yvalue
    omega

theorem outgoing_zero_excluded (y a b c d e r s t u : Nat)
    (ab : a≤1) (bb : b≤1) (cb : c≤1) (db : d≤1) (eb : e≤1)
    (lower : 2≤y) (old13 : (y+a)/10=0)
    (rimage : r=sixth14 y a) (simage : s=sixth15 r b)
    (old15 : (s+c)/10=0) (timage : t=sixth16 s c)
    (uimage : u=fifth17 t 0 d) (old17 : (u+e)/10=1) :
    False := by
  have yb : y≤9 := by omega
  have sum : y+a<10 := by omega
  have rvalue : r=2*y+a := by
    unfold sixth14 at rimage
    rw [Nat.mod_eq_of_lt (by omega : y<10),Nat.mod_eq_of_lt sum] at rimage
    omega
  have rl : 4≤r := by omega
  have rb : r≤18 := by omega
  have quotient : (r+b)/10≤1 := by omega
  have outer : (8+(r+b)/10)%10=8+(r+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have svalue : s=r%10+8+(r+b)/10 := by
    unfold sixth15 at simage
    rw [outer] at simage
    omega
  have slimit : s≤9 := by omega
  have large : 10≤r := by
    by_cases small : r<10
    · have remainder : r%10=r := Nat.mod_eq_of_lt small
      rw [remainder] at svalue
      omega
    · omega
  have quotient_one : (r+b)/10=1 := by omega
  have remainder : r%10=r-10 := by omega
  have rten : r=10 := by
    rw [quotient_one,remainder] at svalue
    omega
  have snine : s=9 := by
    rw [quotient_one,rten] at svalue
    exact svalue
  have czero : c=0 := by omega
  have tnine : t=9 := by
    rw [snine,czero] at timage
    exact timage
  have lastquotient : (9+d)/10≤1 := by omega
  have lastouter : (11+(9+d)/10)%10=1+(9+d)/10 := by omega
  unfold fifth17 at uimage
  rw [tnine] at uimage
  change u=(9+1)%10+(11+(9+d)/10)%10 at uimage
  rw [lastouter] at uimage
  have ulim : u≤2 := by omega
  omega

theorem four_history (b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (old : Terminal13LowFifth.Profile 0 4 0 b c d e q14 q15 q16 q17) :
    ((c=0 ∧ e=1) ∨ (c=1 ∧ e=0)) ∧
    q14=[17,12,12,16,8] ∧ q15=[8,11,6,10,15] ∧
    q16=[17,2,14,1,11+c] ∧ q17=[10,7,6,3+c] := by
  have cases :
      (c=0 ∧ e=1 ∧ q14=[17,12,12,16,8] ∧ q15=[8,11,6,10,15] ∧
        q16=[17,2,14,1,11] ∧ q17=[10,7,6,3]) ∨
      (c=1 ∧ e=0 ∧ q14=[17,12,12,16,8] ∧ q15=[8,11,6,10,15] ∧
        q16=[17,2,14,1,12] ∧ q17=[10,7,6,4]) := by
    simpa [Terminal13LowFifth.Profile] using old
  rcases cases with ⟨cz,eo,h14,h15,h16,h17⟩ | ⟨co,ez,h14,h15,h16,h17⟩
  · refine ⟨Or.inl ⟨cz,eo⟩,h14,h15,?_,?_⟩
    · simpa only [cz] using h16
    · simpa only [cz] using h17
  · refine ⟨Or.inr ⟨co,ez⟩,h14,h15,?_,?_⟩
    · simpa only [co] using h16
    · simpa only [co] using h17

#print axioms image11_seventh
#print axioms image12_sixth
#print axioms image13_sixth
#print axioms image14_sixth
#print axioms image15_sixth
#print axioms image16_fifth
#print axioms incoming_lower
#print axioms outgoing_zero_excluded
#print axioms four_history
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenFour
