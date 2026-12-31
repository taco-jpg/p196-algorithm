import P196.W20ScalarT240.Terminal69NineSeventhFourNineExcludedAlgebra

namespace W20ScalarT240.Terminal72NineSeventhExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh74 (p b : Nat) : Nat := (p+1)%10+(p+b)%10
def seventh75 (u c : Nat) : Nat := u%10+7+(u+c)/10

theorem image73 (n p b : Nat) (hn : n=13 ∨ n=14) :
    (step 73 [11,12,15,13,10,n,p] b).getD 6 0=seventh74 p b := by
  rcases hn with rfl | rfl <;> rfl

theorem image74_seven (u c : Nat) (hu : u≤18) (hc : c≤1) :
    (step 74 [4,6,12,8,2,7,u] c).getD 6 0=seventh75 u c := by
  change u%10+(7+(u+c)/10)%10=u%10+7+(u+c)/10
  have quotient : (u+c)/10≤1 := by omega
  have small : 7+(u+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

/-- Both phase73 cut6 and phase72 cut7 are the retained actual cuts. -/
theorem incoming_nine_ports (n u v w r a c d k : Nat) (hk : k≤1)
    (image : n=Terminal72FourSeventhPreimage.sixth73 9 k)
    (selected : Terminal72FourSeventhPreimage.RefinedIncomingPort n u v w r a c d) :
    (n=13 ∨ n=14) ∧ a=k ∧
      (k=0 → n=13 ∧ u=7 ∧ v=9 ∧ c=0) := by
  have split : k=0 ∨ k=1 := by omega
  rcases split with k0 | k1
  · subst k
    change n=13 at image
    unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
    omega
  · subst k
    change n=14 at image
    unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
    omega

/-- The zero-eighth case is not discarded. Its two following actual
images contradict the retained phase75 cut6zero gate. -/
theorem zero_columns_impossible (s p u v b c d e : Nat)
    (source_gate : (s+b)/10=0)
    (image72 : p=Terminal69NineSeventhFourNineExcluded.seventh73 s 0)
    (target_gate : (p+c)/10=0)
    (image73 : u=seventh74 p c)
    (image74 : v=seventh75 u d)
    (last_gate : (v+e)/10=0) : False := by
  have source_small : s<10 := by omega
  have pimage : p=s+9 := by
    simpa only [Terminal69NineSeventhFourNineExcluded.seventh73,
      Nat.add_zero,Nat.mod_eq_of_lt source_small] using image72
  have s0 : s=0 := by omega
  have p9 : p=9 := by omega
  have c0 : c=0 := by omega
  have u9 : u=9 := by
    simpa only [seventh74,p9,c0] using image73
  have lower : 16≤v := by
    rw [image74,u9]
    unfold seventh75
    omega
  have last_small : v+e<10 := by omega
  omega

theorem image69_six (a : Nat) (ha : a≤1) :
    (step 69 [12,10,1,2,11,9,6] a).getD 6 0=13+a := by
  change 7+(6+a)%10=13+a
  have small : 6+a<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem image70_six (a b : Nat) (ha : a≤1) (hb : b≤1) :
    (step 70 [5,1,3,5,2,9,13+a] b).getD 6 0=3+a := by
  change (13+a)%10+(9+(13+a+b)/10)%10=3+a
  have quotient : (13+a+b)/10=1 := by omega
  rw [quotient]
  change (13+a)%10+0=3+a
  omega

theorem image71_six (a c : Nat) (ha : a≤1) (hc : c≤1) :
    (step 71 [13,6,4,8,7,12,3+a] c).getD 6 0=7+2*a+c := by
  change (3+a+1)%10+(3+a+c)%10=7+2*a+c
  have left_small : 3+a+1<10 := by omega
  have right_small : 3+a+c<10 := by omega
  rw [Nat.mod_eq_of_lt left_small,Nat.mod_eq_of_lt right_small]
  omega

theorem six_predecessor_port (a c p : Nat) (ha : a≤1) (hc : c≤1)
    (image : p=7+2*a+c) (cover : p∈[6,8,9,15,17,18])
    (not_nine : p≠9) : a=0 ∧ c=1 ∧ p=8 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

theorem incoming_eight_port (n u v w r a c d k : Nat) (hk : k≤1)
    (image : n=Terminal72FourSeventhPreimage.sixth73 8 k)
    (selected : Terminal72FourSeventhPreimage.RefinedIncomingPort n u v w r a c d) :
    n=12 ∧ a=1 ∧ u=6 ∧ v=8 ∧ w=17+c ∧ r=9+c := by
  have quotient : (8+k)/10=0 := by omega
  change n=8%10+4+(8+k)/10 at image
  rw [quotient] at image
  change n=12 at image
  unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
  omega

theorem source_fourteen_excluded (p c n : Nat)
    (preimage : Terminal72FourSeventhPreimage.PreimagePort p c n)
    (not_nine : p≠9) : n≠14 := by
  intro fourteen
  unfold Terminal72FourSeventhPreimage.PreimagePort at preimage
  omega

#print axioms image73
#print axioms image74_seven
#print axioms incoming_nine_ports
#print axioms zero_columns_impossible
#print axioms image69_six
#print axioms image70_six
#print axioms image71_six
#print axioms six_predecessor_port
#print axioms incoming_eight_port
#print axioms source_fourteen_excluded
end W20ScalarT240.Terminal72NineSeventhExcluded
