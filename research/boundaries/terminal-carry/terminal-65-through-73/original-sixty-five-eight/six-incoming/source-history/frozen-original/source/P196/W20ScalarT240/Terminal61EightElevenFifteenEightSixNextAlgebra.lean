import P196.W20ScalarT240.Terminal61EightElevenFifteenEightIncomingAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenEightSixNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def next66 (y e : Nat) : Nat := y%10+(y+e)%10
def next67 (u f : Nat) : Nat := (u+1)%10+2+(u+f)/10
def next68 (v g : Nat) : Nat := (v+1)%10+(v+g)%10
def next69 (w h : Nat) : Nat := w%10+1+(w+h)/10

theorem image66 (y e : Nat) :
    ((step 65 [5,13,7,8,6,y] e).take 6).getD 5 0=next66 y e := by
  rfl

theorem image67 (u f : Nat) (hu : u≤18) (hf : f≤1) :
    ((step 66 [11,6,15,16,12,u] f).take 6).getD 5 0=next67 u f := by
  change (u+1)%10+(12+(u+f)/10)%10=(u+1)%10+2+(u+f)/10
  have quotient : (u+f)/10≤1 := by omega
  have remainder : (12+(u+f)/10)%10=2+(u+f)/10 := by omega
  rw [remainder]
  omega

theorem image68 (v g : Nat) :
    ((step 67 [11,8,12,13,10,v] g).take 6).getD 5 0=next68 v g := by
  rfl

theorem image69 (w h : Nat) (hw : w≤18) (hh : h≤1) :
    ((step 68 [3,18,5,8,1,w] h).take 5).getD 4 0=next69 w h := by
  change w%10+(1+(w+h)/10)%10=w%10+1+(w+h)/10
  have quotient : (w+h)/10≤1 := by omega
  have remainder : (1+(w+h)/10)%10=1+(w+h)/10 := by omega
  rw [remainder]
  omega

theorem moving64_six_preimage (u k : Nat) (hu : u≤9) (hk : k≤1)
    (image : ((step 64 [15,9,3,13,13,u] k).take 5).getD 4 0=6) :
    u=2 := by
  change (u+1)%10+(13+(u+k)/10)%10=6 at image
  have quotient : (u+k)/10≤1 := by omega
  have remainder : (13+(u+k)/10)%10=3+(u+k)/10 := by omega
  rw [remainder] at image
  by_cases nine : u=9
  · subst u
    change 0+(3+(9+k)/10)=6 at image
    omega
  · have lowSmall : u+1<10 := by omega
    have highSmall : u+k<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall,Nat.div_eq_of_lt highSmall] at image
    omega

theorem moving64_two_lower (s k : Nat) (hs : s≤18) (hk : k≤1) :
    2≤((step 64 [15,9,3,13,13,2,s] k).take 6).getD 5 0 := by
  change 2≤s%10+(2+(s+k)/10)%10
  have quotient : (s+k)/10≤1 := by omega
  have remainder : (2+(s+k)/10)%10=2+(s+k)/10 := by omega
  rw [remainder]
  omega

private theorem final_three
    (w h z : Nat) (lower : 5≤w) (upper : w≤18) (hh : h≤1)
    (image : z=next69 w h) (choice : z=0 ∨ z=3) : w=11 ∧ z=3 := by
  change z=w%10+1+(w+h)/10 at image
  have positive : 1≤z := by omega
  have zThree : z=3 := by omega
  have wEleven : w=11 := by
    by_cases small : w≤8
    · have lowSmall : w<10 := by omega
      have highSmall : w+h<10 := by omega
      rw [Nat.mod_eq_of_lt lowSmall,Nat.div_eq_of_lt highSmall] at image
      omega
    · by_cases nine : w=9
      · subst w
        change z=9+1+(9+h)/10 at image
        omega
      · have quotient : (w+h)/10=1 := by omega
        have remainder : w%10=w-10 := by omega
        rw [quotient,remainder] at image
        omega
  exact ⟨wEleven,zThree⟩

private theorem middle_five
    (v g w h z : Nat) (lower : 2≤v) (hg : g≤1) (hh : h≤1)
    (source : (v+g)/10=0) (upperW : w≤18)
    (imageW : w=next68 v g) (imageZ : z=next69 w h)
    (choice : z=0 ∨ z=3) : v=5 ∧ g=0 ∧ w=11 ∧ z=3 := by
  have highSmall : v+g<10 := by omega
  have upperV : v≤9 := by omega
  change w=(v+1)%10+(v+g)%10 at imageW
  rw [Nat.mod_eq_of_lt highSmall] at imageW
  by_cases nine : v=9
  · subst v
    have zero : g=0 := by omega
    subst g
    change w=0+9 at imageW
    have zLarge : 10≤z := by
      rw [imageW] at imageZ
      change z=9+1+(9+h)/10 at imageZ
      omega
    omega
  · have lowSmall : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall] at imageW
    have lowerW : 5≤w := by omega
    have last := final_three w h z lowerW upperW hh imageZ choice
    have vFive : v=5 := by omega
    have gZero : g=0 := by omega
    exact ⟨vFive,gZero,last.1,last.2⟩

private theorem shifted_five
    (u f : Nat) (hu : u≤18) (hf : f≤1) (image : next67 u f=5) :
    u=2 ∨ u=11 := by
  change (u+1)%10+2+(u+f)/10=5 at image
  by_cases small : u≤8
  · have lowSmall : u+1<10 := by omega
    have highSmall : u+f<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall,Nat.div_eq_of_lt highSmall] at image
    exact Or.inl (by omega)
  · by_cases nine : u=9
    · subst u
      change 0+2+(9+f)/10=5 at image
      have quotient : (9+f)/10≤1 := by omega
      omega
    · have quotient : (u+f)/10=1 := by omega
      have remainder : (u+1)%10=u-9 := by omega
      rw [quotient,remainder] at image
      exact Or.inr (by omega)

theorem next_six_port
    (y e f g h u v w z : Nat)
    (hy : y≤18) (he : e≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (hu : u≤18) (hw : w≤18)
    (source : (y+e)/10=0) (middle : (v+g)/10=0)
    (imageU : u=next66 y e) (imageV : v=next67 u f)
    (imageW : w=next68 v g) (imageZ : z=next69 w h)
    (choice : z=0 ∨ z=3) :
    ((y=1 ∧ e=0 ∧ u=2) ∨ (y=5 ∧ e=1 ∧ u=11)) ∧
      g=0 ∧ v=5 ∧ w=11 ∧ z=3 := by
  have lowerV : 2≤v := by
    rw [imageV]
    unfold next67
    omega
  have mid := middle_five v g w h z lowerV hg hh middle hw imageW imageZ choice
  have uChoice := shifted_five u f hu hf (imageV.symm.trans mid.1)
  have highSmall : y+e<10 := by omega
  have lowSmall : y<10 := by omega
  change u=y%10+(y+e)%10 at imageU
  rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at imageU
  have early : (y=1 ∧ e=0 ∧ u=2) ∨ (y=5 ∧ e=1 ∧ u=11) := by
    rcases uChoice with two | eleven
    · exact Or.inl ⟨by omega,by omega,two⟩
    · exact Or.inr ⟨by omega,by omega,eleven⟩
  exact ⟨early,mid.2.1,mid.1,mid.2.2.1,mid.2.2.2⟩

#print axioms image66
#print axioms image67
#print axioms image68
#print axioms image69
#print axioms moving64_six_preimage
#print axioms moving64_two_lower
#print axioms next_six_port
end W20ScalarT240.Terminal61EightElevenFifteenEightSixNext
