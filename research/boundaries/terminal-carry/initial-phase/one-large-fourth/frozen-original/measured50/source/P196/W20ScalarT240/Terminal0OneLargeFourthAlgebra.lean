import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Five early images from [17,3,1,n], with 12<=n<=18.
The terminal input is the established phase5 second cover. -/
namespace W20ScalarT240.Terminal0OneLargeFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def third1 (n : Nat) : Nat := n-8
def third2 (n a : Nat) : Nat := 2*third1 n+a
def third3 (n a : Nat) : Nat := third2 n a%10
def third4 (n a c : Nat) : Nat := (third3 n a+1)%10+third3 n a+c
def second5 (n a c d : Nat) : Nat :=
  third4 n a c%10+7+(third4 n a c+d)/10

def Selected (n a c m : Nat) : Prop :=
  (n=13 ∧ a=0 ∧ c=1 ∧ m=9) ∨
  (n=13 ∧ a=1 ∧ c=0 ∧ m=10) ∨
  (n=14 ∧ a=1 ∧ c=0 ∧ m=14) ∨
  (n=15 ∧ a=1 ∧ c=0 ∧ m=9) ∨
  (n=15 ∧ a=1 ∧ c=1 ∧ m=10) ∨
  (n=16 ∧ a=1 ∧ c=1 ∧ m=14)

theorem image0 (n e : Nat) (hn : 12≤n) (hn' : n≤18) (he : e≤1) :
    step 0 [17,3,1,n] e=[11,4,third1 n] := by
  change [4+(17+(3+(1+(n+e)/10)/10)/10)%10,
    1+(3+(1+(n+e)/10)/10)%10,n%10+(1+(n+e)/10)%10]=[11,4,n-8]
  have h0 : 4+(17+(3+(1+(n+e)/10)/10)/10)%10=11 := by omega
  have h1 : 1+(3+(1+(n+e)/10)/10)%10=4 := by omega
  have h2 : n%10+(1+(n+e)/10)%10=n-8 := by omega
  rw [h0,h1,h2]

theorem image1 (y a : Nat) (ha : a≤1) (hcut : (y+a)/10=0) :
    step 1 [11,4,y] a=[3,9,2*y+a] := by
  change [2+(11+(4+(y+a)/10)/10)%10,
    5+(4+(y+a)/10)%10,y%10+(y+a)%10]=[3,9,2*y+a]
  have h0 : 2+(11+(4+(y+a)/10)/10)%10=3 := by omega
  have h1 : 5+(4+(y+a)/10)%10=9 := by omega
  have h2 : y%10+(y+a)%10=2*y+a := by omega
  rw [h0,h1,h2]

theorem image2 (z b : Nat) (hb : b≤1) (hcut : (z+b)/10=1) :
    step 2 [3,9,z] b=[9,13,z%10] := by
  change [9,9+(3+(9+(z+b)/10)/10)%10,
    z%10+(9+(z+b)/10)%10]=[9,13,z%10]
  have h1 : 9+(3+(9+(z+b)/10)/10)%10=13 := by omega
  have h2 : z%10+(9+(z+b)/10)%10=z%10 := by omega
  rw [h1,h2]

theorem image3 (v c : Nat) (hc : c≤1) (hcut : (v+c)/10=0) :
    step 3 [9,13,v] c=[0,7,(v+1)%10+v+c] := by
  change [0+(9+(13+(v+c)/10)/10)%10,
    4+(13+(v+c)/10)%10,(v+1)%10+(v+c)%10]=[0,7,(v+1)%10+v+c]
  have h0 : 0+(9+(13+(v+c)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(v+c)/10)%10=7 := by omega
  have h2 : (v+1)%10+(v+c)%10=(v+1)%10+v+c := by omega
  rw [h0,h1,h2]

theorem image4 (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 4 [0,7,w] d=[7,w%10+7+(w+d)/10] := by
  change [7+(0+(7+(w+d)/10)/10)%10,
    w%10+(7+(w+d)/10)%10]=[7,w%10+7+(w+d)/10]
  have h0 : 7+(0+(7+(w+d)/10)/10)%10=7 := by omega
  have h1 : w%10+(7+(w+d)/10)%10=w%10+7+(w+d)/10 := by omega
  rw [h0,h1]

private theorem phase5_preimage
    (w d m : Nat) (hw : w≤18) (hd : d≤1)
    (image : m=w%10+7+(w+d)/10)
    (values : m=9 ∨ m=10 ∨ m=14) :
    (w=2 ∧ m=9) ∨ (w=3 ∧ m=10) ∨ (w=7 ∧ m=14) ∨
    (w=11 ∧ m=9) ∨ (w=12 ∧ m=10) ∨ (w=16 ∧ m=14) := by
  by_cases small : w≤8
  · have div : (w+d)/10=0 := by omega
    have rem : w%10=w := by omega
    rcases values with h9 | h10 | h14 <;> omega
  · have nine : w≠9 := by
      intro eq
      subst w
      rcases values with h9 | h10 | h14 <;> omega
    have lower : 10≤w := by omega
    have div : (w+d)/10=1 := by omega
    have rem : w%10=w-10 := by omega
    rcases values with h9 | h10 | h14 <;> omega

theorem selected
    (n a b c d : Nat)
    (hn : 12≤n) (hn' : n≤18)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (cut1 : (third1 n+a)/10=0)
    (cut2 : (third2 n a+b)/10=1)
    (cut3 : (third3 n a+c)/10=0)
    (values : second5 n a c d=9 ∨ second5 n a c d=10 ∨
      second5 n a c d=14) :
    Selected n a c (second5 n a c d) := by
  have ydef : third1 n=n-8 := rfl
  have y : 4≤third1 n ∧ third1 n≤9 := by omega
  have zdef : third2 n a=2*third1 n+a := rfl
  have z : 9≤third2 n a ∧ third2 n a≤18 := by omega
  have remainder : third3 n a=third2 n a%10 := rfl
  have v : third3 n a≤9 := by omega
  have w : third4 n a c≤18 := by
    dsimp only [third4]
    omega
  have port := phase5_preimage (third4 n a c) d (second5 n a c d)
    w hd rfl values
  have vne : third3 n a≠9 := by
    intro eq
    have c0 : c=0 := by omega
    have w9 : third4 n a c=9 := by
      simp only [third4,eq,c0]
    rcases port with p | p | p | p | p | p <;> omega
  have vlo : third3 n a≤8 := by omega
  have linear : third4 n a c=2*third3 n a+1+c := by
    dsimp only [third4]
    omega
  have z10 : 10≤third2 n a := by
    by_cases eq : third2 n a=9
    · have v9 : third3 n a=9 := by omega
      exact False.elim (vne v9)
    · omega
  have zremainder : third2 n a=third3 n a+10 := by omega
  have zlinear : third2 n a=2*(n-8)+a := rfl
  unfold Selected
  rcases port with p | p | p | p | p | p <;> omega

theorem selected_values (n a c m : Nat) (h : Selected n a c m) :
    n∈[13,14,15,16] := by
  unfold Selected at h
  simp only [List.mem_cons,List.mem_singleton]
  rcases h with h | h | h | h | h | h <;> omega

#print axioms image0
#print axioms image1
#print axioms image2
#print axioms image3
#print axioms image4
#print axioms selected
#print axioms selected_values
end W20ScalarT240.Terminal0OneLargeFourth
