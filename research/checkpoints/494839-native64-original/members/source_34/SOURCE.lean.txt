import P196.W20ScalarT240.Terminal72FourSeventhPreimageAlgebra

namespace W20ScalarT240.Terminal72EighteenSeventhExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh73 (r a : Nat) : Nat := (r+1)%10+(18+(r+a)/10)%10
def seventh74 (t b : Nat) : Nat := (t+1)%10+(t+b)%10
def seventh75 (u c : Nat) : Nat := u%10+7+(u+c)/10

theorem image72 (r a : Nat) :
    (step 72 [7,13,8,16,15,4,18,r] a).getD 6 0=seventh73 r a := by
  rfl

theorem image73 (t b : Nat) :
    (step 73 [11,12,15,13,10,13,t] b).getD 6 0=seventh74 t b := by
  rfl

theorem image74 (u c : Nat) (hu : u≤18) (hc : c≤1) :
    (step 74 [4,6,12,8,2,7,u] c).getD 6 0=seventh75 u c := by
  change (u+0)%10+(7+(u+c)/10)%10=u%10+7+(u+c)/10
  have quotient : (u+c)/10≤1 := by omega
  have small : 7+(u+c)/10<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]
  omega

/-- The retained full incoming selection supplies both old zero cuts. -/
theorem incoming_eighteen (n u v w r a c d k : Nat) (hk : k≤1)
    (image : n=Terminal72FourSeventhPreimage.sixth73 18 k)
    (selected : Terminal72FourSeventhPreimage.RefinedIncomingPort n u v w r a c d) :
    n=13 ∧ a=0 ∧ u=7 ∧ v=9 ∧ c=0 := by
  have quotient : (18+k)/10=1 := by omega
  have n13 : n=13 := by
    unfold Terminal72FourSeventhPreimage.sixth73 at image
    rw [quotient] at image
    exact image
  unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
  omega

theorem lower73 (r a : Nat) (hr : r≤18) (ha : a≤1) :
    8≤seventh73 r a := by
  have quotient : (r+a)/10=0 ∨ (r+a)/10=1 := by omega
  unfold seventh73
  rcases quotient with h | h <;> rw [h] <;> omega

/-- The old actual73 cut6 and old actual75 cut6 are zero. The independent
new actual73/74/75 cut7 values are b/c/d. -/
theorem late_impossible (t u v b c d : Nat)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (lower : 8≤t)
    (gate73 : (t+b)/10=0)
    (image73 : u=seventh74 t b)
    (image74 : v=seventh75 u c)
    (gate75 : (v+d)/10=0) : False := by
  have cases : t=8 ∨ t=9 := by omega
  rcases cases with t8 | t9
  · subst t
    have small : 8+b<10 := by omega
    have uvalue : u=17+b := by
      change u=9+(8+b)%10 at image73
      rw [Nat.mod_eq_of_lt small] at image73
      omega
    have quotient : (u+c)/10=1 := by omega
    have residue : u%10=u-10 := by omega
    unfold seventh75 at image74
    rw [quotient,residue] at image74
    omega
  · subst t
    have b0 : b=0 := by omega
    rw [b0] at image73
    change u=9 at image73
    subst u
    change v=16+(9+c)/10 at image74
    omega

theorem columns_impossible (r t u v a b c d : Nat)
    (hr : r≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image72 : t=seventh73 r a)
    (gate73 : (t+b)/10=0)
    (image73 : u=seventh74 t b)
    (image74 : v=seventh75 u c)
    (gate75 : (v+d)/10=0) : False := by
  have lower : 8≤t := by
    rw [image72]
    exact lower73 r a hr ha
  exact late_impossible t u v b c d hb hc hd lower gate73 image73 image74 gate75

theorem low72_seven (l : Nat) (hl : l≤1) :
    (norm [7,13,8,16,15,4,18] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem low73_six (l : Nat) (hl : l≤1) :
    (norm [11,12,15,13,10,13] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem low74_six (l : Nat) (hl : l≤1) :
    (norm [4,6,12,8,2,7] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem image69_eight (a : Nat) (ha : a≤1) :
    (step 69 [12,10,1,2,11,9,8] a).getD 6 0=17+a := by
  change 9+(8+a)%10=17+a
  have small : 8+a<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem image70_eight (a b : Nat) (ha : a≤1) (hb : b≤1) :
    (step 70 [5,1,3,5,2,9,17+a] b).getD 6 0=7+a := by
  change (17+a)%10+(9+(17+a+b)/10)%10=7+a
  have quotient : (17+a+b)/10=1 := by omega
  have residue : (17+a)%10=7+a := by omega
  rw [quotient,residue]
  rfl

theorem image71_eight (a c : Nat) (ha : a≤1) (hc : c≤1) :
    (step 71 [13,6,4,8,7,12,7+a] c).getD 6 0=15+2*a+c := by
  change (7+a+1)%10+(7+a+c)%10=15+2*a+c
  have first : 7+a+1<10 := by omega
  have second : 7+a+c<10 := by omega
  rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt second]
  omega

/-- Removing the actual72 eighteenth coefficient removes precisely the
a=c=1 alternative in the original actual69 eighth-coefficient fibre. -/
theorem eight_ports (p a c : Nat) (ha : a≤1) (hc : c≤1)
    (image : p=15+2*a+c) (cover : p∈[6,8,9,15,17,18]) (not18 : p≠18) :
    c=0 ∧ ((a=0 ∧ p=15) ∨ (a=1 ∧ p=17)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

#print axioms image72
#print axioms image73
#print axioms image74
#print axioms incoming_eighteen
#print axioms lower73
#print axioms late_impossible
#print axioms columns_impossible
#print axioms low72_seven
#print axioms low73_six
#print axioms low74_six
#print axioms image69_eight
#print axioms image70_eight
#print axioms image71_eight
#print axioms eight_ports
end W20ScalarT240.Terminal72EighteenSeventhExcluded
