import P196.W20ScalarT240.Terminal72EighteenSeventhExcludedAlgebra

namespace W20ScalarT240.Terminal69EightSeventhHighCut
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth68 (s a : Nat) : Nat := (s+1)%10+(s+a)%10
def seventh69 (e b : Nat) : Nat := e%10+(e+b)/10
def eighth69 (e n b : Nat) : Nat := (n+e/10)%10+(e+(n+b)/10)%10
def eighth70 (r a : Nat) : Nat := r%10+(r+a)%10
def eighth71 (u b : Nat) : Nat := (u+1)%10+(17+(u+b)/10)%10

theorem image67 (s a : Nat) :
    (step 67 [11,8,10,9,15,8,10,s] a).getD 7 0=eighth68 s a := by
  rfl

theorem image68 (e b : Nat) (he : e≤18) (hb : b≤1) :
    (step 68 [3,18,1,0,11,18,0,e] b).getD 6 0=seventh69 e b := by
  change (e+0)%10+(0+(e+b)/10)%10=e%10+(e+b)/10
  have quotient : (e+b)/10<10 := by omega
  rw [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt quotient]

theorem source_fibres (s e a b k : Nat)
    (hs : s≤18) (he : e≤18) (ha : a≤1) (hb : b≤1)
    (gate67 : (s+a)/10=0)
    (image67 : e=eighth68 s a) (image68 : 8=seventh69 e b)
    (link68 : k=(e+b)/10) :
    (s=3 ∧ a=1 ∧ e=8 ∧ k=0) ∨
    (s=8 ∧ a=0 ∧ e=17 ∧ k=1) := by
  have evalues : e=8 ∨ e=17 := by
    unfold seventh69 at image68
    by_cases small : e<10
    · rw [Nat.mod_eq_of_lt small] at image68
      have eb : e≤8 := by omega
      have sum_small : e+b<10 := by omega
      have quotient : (e+b)/10=0 := Nat.div_eq_of_lt sum_small
      rw [quotient] at image68
      exact Or.inl (by omega)
    · have quotient : (e+b)/10=1 := by omega
      have residue : e%10=e-10 := by omega
      rw [quotient,residue] at image68
      exact Or.inr (by omega)
  have sum_small : s+a<10 := by omega
  have sb : s≤9 := by omega
  have not9 : s≠9 := by
    intro nine
    have a0 : a=0 := by omega
    rw [nine,a0] at image67
    change e=9 at image67
    omega
  have next_small : s+1<10 := by omega
  unfold eighth68 at image67
  rw [Nat.mod_eq_of_lt next_small,Nat.mod_eq_of_lt sum_small] at image67
  rcases evalues with eight | seventeen
  · exact Or.inl ⟨by omega,by omega,eight,by omega⟩
  · exact Or.inr ⟨by omega,by omega,seventeen,by omega⟩

theorem scalar67_disjoint (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s=3 ∨ s=8) :
    s≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide

theorem image68_ninth (e n b : Nat) :
    (step 68 [3,18,1,0,11,18,0,e,n] b).getD 7 0=eighth69 e n b := by
  rfl

theorem lower69 (e n b : Nat)
    (he : e=8 ∨ e=17) (hn : n≤18) (hb : b≤1) :
    7≤eighth69 e n b := by
  have quotient : (n+b)/10=0 ∨ (n+b)/10=1 := by omega
  rcases he with rfl | rfl <;> rcases quotient with h | h <;>
    unfold eighth69 <;> rw [h] <;> omega

theorem image69_eighth (r a : Nat) :
    (step 69 [12,10,1,2,11,9,8,r] a).getD 7 0=eighth70 r a := by
  change (r+0)%10+(r+a)%10=r%10+(r+a)%10
  rw [Nat.add_zero]

theorem image70_eighth (u b : Nat) :
    (step 70 [5,1,3,5,2,9,17,u] b).getD 7 0=eighth71 u b := by
  rfl

theorem low_branch_impossible (r u v a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (lower : 7≤r)
    (gate69 : (r+a)/10=0)
    (image69 : u=eighth70 r a)
    (image70 : v=eighth71 u b)
    (gate71 : (v+c)/10=0) : False := by
  have rsmall : r<10 := by omega
  have sum_small : r+a<10 := by omega
  unfold eighth70 at image69
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt sum_small] at image69
  have ub : 14≤u ∧ u≤18 := by omega
  have quotient : (u+b)/10=1 := by omega
  have residue : (u+1)%10=u-9 := by omega
  unfold eighth71 at image70
  rw [quotient,residue] at image70
  have lower71 : 13≤v := by omega
  omega

theorem low67_seven (l : Nat) (hl : l≤1) :
    (norm [11,8,10,9,15,8,10] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low68_seven (l : Nat) (hl : l≤1) :
    (norm [3,18,1,0,11,18,0] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low69_seven (l : Nat) (hl : l≤1) :
    (norm [12,10,1,2,11,9,8] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low70_seventeen (l : Nat) (hl : l≤1) :
    (norm [5,1,3,5,2,9,17] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms image67
#print axioms image68
#print axioms source_fibres
#print axioms scalar67_disjoint
#print axioms image68_ninth
#print axioms lower69
#print axioms image69_eighth
#print axioms image70_eighth
#print axioms low_branch_impossible
#print axioms low67_seven
#print axioms low68_seven
#print axioms low69_seven
#print axioms low70_seventeen
end W20ScalarT240.Terminal69EightSeventhHighCut
