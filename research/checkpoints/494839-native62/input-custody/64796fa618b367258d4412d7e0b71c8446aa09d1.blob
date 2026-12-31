import P196.W20ScalarT240.Terminal72FourSeventhPreimageAlgebra

namespace W20ScalarT240.Terminal69NineSeventhFourNineExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh70 (a : Nat) : Nat := (9+a)%10
def eighth72 (r a : Nat) : Nat := (r+1)%10+(r+a)%10
def seventh73 (s c : Nat) : Nat := s%10+(9+c)%10

theorem image69 (a : Nat) :
    (step 69 [12,10,1,2,11,9,9] a).getD 6 0=seventh70 a := by
  change 0+(9+a)%10=(9+a)%10
  exact Nat.zero_add _

theorem image70 :
    (step 70 [5,1,3,5,2,9,9] 1).getD 6 0=9 := by
  rfl

theorem image71 :
    (step 71 [13,6,4,8,7,12,9] 0).getD 6 0=9 := by
  rfl

theorem image71_eighth (r a : Nat) :
    (step 71 [13,6,4,8,7,12,9,r] a).getD 7 0=eighth72 r a := by
  rfl

theorem image72 (s b : Nat) :
    (step 72 [7,13,8,16,15,4,9,s] b).getD 6 0=
      seventh73 s ((s+b)/10) := by
  change (s+0)%10+(9+(s+b)/10)%10=s%10+(9+(s+b)/10)%10
  rw [Nat.add_zero]

theorem first_gate (p a b : Nat) (ha : a≤1) (hb : b≤1)
    (image : p=seventh70 a) (gate : (p+b)/10=1) :
    a=0 ∧ p=9 ∧ b=1 := by
  have cases : a=0 ∨ a=1 := by omega
  rcases cases with h | h
  · subst a
    change p=9 at image
    omega
  · subst a
    change p=0 at image
    omega

theorem middle_zero (c : Nat) (hc : c≤1) (gate : (9+c)/10=0) : c=0 := by
  omega

/-- The old phase73 cut6 equals the old phase72 cut7 only in the SAME
seventh72=9 fibre. The complete incoming selection supplies this equality. -/
theorem incoming_cut_nine (n u v w r a c d k : Nat) (hk : k≤1)
    (image : n=Terminal72FourSeventhPreimage.sixth73 9 k)
    (selected : Terminal72FourSeventhPreimage.RefinedIncomingPort n u v w r a c d) :
    a=k := by
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with h | h
  · subst k
    change n=13 at image
    unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
    omega
  · subst k
    change n=14 at image
    unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
    omega

theorem eighth_positive (r a : Nat) (ha : a≤1)
    (gate : (r+a)/10=0) : 1≤eighth72 r a := by
  have small : r+a<10 := by omega
  have bound : r≤9 := by omega
  by_cases h : r<9
  · have left_small : r+1<10 := by omega
    unfold eighth72
    rw [Nat.mod_eq_of_lt left_small,Nat.mod_eq_of_lt small]
    omega
  · have r9 : r=9 := by omega
    have a0 : a=0 := by omega
    subst r
    subst a
    decide

/-- Independent new source72 cut8 and target73 cut7 remain separate.
The zero old-cut arm is impossible; the one arm reaches the exact trap. -/
theorem moving_forces_trap (s v b c a : Nat)
    (hs : s≤18) (hb : b≤1) (hc : c≤1) (ha : a≤1)
    (positive : 1≤s) (source_link : a=(s+b)/10)
    (image : v=seventh73 s a) (target_link : a=(v+c)/10) :
    a=1 ∧ s=9 ∧ b=1 ∧ c=1 := by
  by_cases a0 : a=0
  · have small : s<10 := by omega
    have value : v=s+9 := by
      simpa only [seventh73,a0,Nat.add_zero,Nat.mod_eq_of_lt small] using image
    omega
  · have a1 : a=1 := by omega
    rw [a1] at image source_link target_link
    have value : v=s%10 := by
      simpa only [seventh73,Nat.add_zero] using image
    have mod_bound : s%10<10 := Nat.mod_lt _ (by decide)
    have v9 : v=9 := by omega
    have c1 : c=1 := by omega
    have residue : s%10=9 := by omega
    have s9 : s=9 := by omega
    have b1 : b=1 := by omega
    exact ⟨a1,s9,b1,c1⟩

theorem low71_seven (l : Nat) (hl : l≤1) :
    (norm [13,6,4,8,7,12,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem low72_seven (l : Nat) (hl : l≤1) :
    (norm [7,13,8,16,15,4,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem low72_eight (l : Nat) (hl : l≤1) :
    (norm [7,13,8,16,15,4,9,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with h | h <;> subst l <;> rfl

theorem image69_four (a : Nat) (ha : a≤1) :
    (step 69 [12,10,1,2,11,9,4] a).getD 6 0=9+a := by
  change 5+(4+a)%10=9+a
  have small : 4+a<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem image70_ten (b : Nat) (hb : b≤1) :
    (step 70 [5,1,3,5,2,9,10] b).getD 6 0=0 := by
  change 0+(9+(10+b)/10)%10=0
  have quotient : (10+b)/10=1 := by omega
  rw [quotient]

theorem image71_zero (c : Nat) (hc : c≤1) :
    (step 71 [13,6,4,8,7,12,0] c).getD 6 0=1+c := by
  change 1+(0+c)%10=1+c
  have small : c<10 := by omega
  rw [Nat.zero_add,Nat.mod_eq_of_lt small]

theorem predecessor_small_excluded (p c : Nat) (hc : c≤1)
    (image : p=1+c) (cover : p∈[6,8,9,15,17,18]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

#print axioms image69
#print axioms image70
#print axioms image71
#print axioms image71_eighth
#print axioms image72
#print axioms first_gate
#print axioms middle_zero
#print axioms incoming_cut_nine
#print axioms eighth_positive
#print axioms moving_forces_trap
#print axioms low71_seven
#print axioms low72_seven
#print axioms low72_eight
#print axioms image69_four
#print axioms image70_ten
#print axioms image71_zero
#print axioms predecessor_small_excluded
end W20ScalarT240.Terminal69NineSeventhFourNineExcluded
