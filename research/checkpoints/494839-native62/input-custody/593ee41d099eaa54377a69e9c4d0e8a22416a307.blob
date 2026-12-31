import P196.W20ScalarT240.Terminal69EightSeventhHighCutAlgebra
import P196.W20ScalarT240.Terminal72NineSeventhExcludedAlgebra
import P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureAlgebra

namespace W20ScalarT240.Terminal69SixSeventhColumnRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev eighth68 := Terminal69EightSeventhHighCut.eighth68
abbrev seventh69 := Terminal69EightSeventhHighCut.seventh69
abbrev eighth69 := Terminal69EightSeventhHighCut.eighth69
abbrev eighth70 := Terminal69EightSeventhHighCut.eighth70
def eighth71 (u b : Nat) : Nat := (u+1)%10+(13+(u+b)/10)%10
def seventh73 (w c : Nat) : Nat := w%10+8+(w+c)/10

theorem source_fibres (s e a b k : Nat)
    (hs : s≤18) (he : e≤18) (ha : a≤1) (hb : b≤1)
    (gate67 : (s+a)/10=0)
    (image67 : e=eighth68 s a) (image68 : 6=seventh69 e b)
    (link68 : k=(e+b)/10) :
    (s=2 ∧ a=1 ∧ e=6 ∧ k=0) ∨
    (s=7 ∧ a=0 ∧ e=15 ∧ k=1) := by
  have evalues : e=6 ∨ e=15 := by
    change 6=e%10+(e+b)/10 at image68
    by_cases small : e<10
    · rw [Nat.mod_eq_of_lt small] at image68
      have eb : e≤6 := by omega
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
  change e=(s+1)%10+(s+a)%10 at image67
  rw [Nat.mod_eq_of_lt next_small,Nat.mod_eq_of_lt sum_small] at image67
  rcases evalues with six | fifteen
  · exact Or.inl ⟨by omega,by omega,six,by omega⟩
  · exact Or.inr ⟨by omega,by omega,fifteen,by omega⟩

theorem scalar67_disjoint (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s=2 ∨ s=7) :
    s≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide

theorem lower69 (e n b : Nat)
    (he : e=6 ∨ e=15) (hn : n≤18) (hb : b≤1) :
    5≤eighth69 e n b := by
  have quotient : (n+b)/10=0 ∨ (n+b)/10=1 := by omega
  change 5≤(n+e/10)%10+(e+(n+b)/10)%10
  rcases he with rfl | rfl <;> rcases quotient with h | h <;>
    rw [h] <;> omega

theorem image69_eighth (r a : Nat) :
    (step 69 [12,10,1,2,11,9,6,r] a).getD 7 0=eighth70 r a := by
  change (r+0)%10+(r+a)%10=r%10+(r+a)%10
  rw [Nat.add_zero]

theorem image70_eighth (u b : Nat) :
    (step 70 [5,1,3,5,2,9,13,u] b).getD 7 0=eighth71 u b := by
  rfl

theorem image71_eighth (v b : Nat) :
    (step 71 [13,6,4,8,7,12,3,v] b).getD 7 0=
      Terminal69EightSeventhSeventeenFuture.eighth72 v b := by
  change (v+0)%10+(v+b)%10=v%10+(v+b)%10
  rw [Nat.add_zero]

theorem image72_seventh (w c : Nat) (hw : w≤18) (hc : c≤1) :
    (step 72 [7,13,8,16,15,4,8,w] c).getD 6 0=seventh73 w c := by
  change (w+0)%10+(8+(w+c)/10)%10=w%10+8+(w+c)/10
  have quotient : (w+c)/10≤1 := by omega
  have small : 8+(w+c)/10<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]
  omega

theorem first_bounds (r u v a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (lower : 5≤r)
    (gate69 : (r+a)/10=0)
    (image69 : u=eighth70 r a)
    (image70 : v=eighth71 u b)
    (gate71 : (v+c)/10=1) :
    7≤r ∧ r≤9 ∧ u=2*r+a ∧ v+5=u ∧
      9≤v ∧ v≤13 ∧ (u+b)/10=1 := by
  have rsmall : r<10 := by omega
  have sum_small : r+a<10 := by omega
  change u=r%10+(r+a)%10 at image69
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt sum_small] at image69
  have ub : 10≤u ∧ u≤18 := by omega
  have quotient : (u+b)/10=1 := by omega
  have residue : (u+1)%10=u-9 := by omega
  unfold eighth71 at image70
  rw [quotient,residue] at image70
  change v=u-9+4 at image70
  omega

def EarlyPort (r u v a : Nat) : Prop :=
  (r=7 ∧ a=0 ∧ u=14 ∧ v=9) ∨
  (r=7 ∧ a=1 ∧ u=15 ∧ v=10) ∨
  (r=8 ∧ a=0 ∧ u=16 ∧ v=11) ∨
  (r=8 ∧ a=1 ∧ u=17 ∧ v=12) ∨
  (r=9 ∧ a=0 ∧ u=18 ∧ v=13)

theorem first_ports (r u v a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (lower : 5≤r)
    (gate69 : (r+a)/10=0)
    (image69 : u=eighth70 r a)
    (image70 : v=eighth71 u b)
    (gate71 : (v+c)/10=1) : EarlyPort r u v a := by
  have bounds := first_bounds r u v a b c ha hb hc lower
    gate69 image69 image70 gate71
  have rcases' : r=7 ∨ r=8 ∨ r=9 := by omega
  have acases : a=0 ∨ a=1 := by omega
  rcases rcases' with rfl | rfl | rfl <;>
    rcases acases with rfl | rfl <;> simp_all [EarlyPort] <;> omega

theorem late_forbidden_values (v f g j : Nat)
    (hf : f≤1) (hg : g≤1) (hj : j≤1)
    (values : v=11 ∨ v=12 ∨ v=15 ∨ v=16)
    (gate : (Terminal69EightSeventhSeventeenFuture.sixth77
      (Terminal69EightSeventhSeventeenFuture.seventh76 v f) g+j)/10=0) : False := by
  have fc : f=0 ∨ f=1 := by omega
  have gc : g=0 ∨ g=1 := by omega
  have jc : j=0 ∨ j=1 := by omega
  rcases values with rfl | rfl | rfl | rfl <;>
    rcases fc with rfl | rfl <;>
    rcases gc with rfl | rfl <;>
    rcases jc with rfl | rfl <;>
    simp [Terminal69EightSeventhSeventeenFuture.sixth77,
      Terminal69EightSeventhSeventeenFuture.seventh76] at gate

theorem twelve_zero_future_values (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1) :
    let v := Terminal69EightSeventhSeventeenFuture.seventh75
      (Terminal69EightSeventhSeventeenFuture.seventh74 (seventh73 4 c) d) e
    v=11 ∨ v=12 := by
  have cc : c=0 ∨ c=1 := by omega
  have dc : d=0 ∨ d=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases cc with rfl | rfl <;> rcases dc with rfl | rfl <;>
    rcases ec with rfl | rfl <;>
    simp [seventh73,Terminal69EightSeventhSeventeenFuture.seventh74,
      Terminal69EightSeventhSeventeenFuture.seventh75]

theorem thirteen_zero_zero_future_values (c e : Nat)
    (hc : c≤1) (he : e≤1) :
    let v := Terminal69EightSeventhSeventeenFuture.seventh75
      (Terminal69EightSeventhSeventeenFuture.seventh74 (seventh73 6 c) 0) e
    v=15 ∨ v=16 := by
  have cc : c=0 ∨ c=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases cc with rfl | rfl <;> rcases ec with rfl | rfl <;>
    simp [seventh73,Terminal69EightSeventhSeventeenFuture.seventh74,
      Terminal69EightSeventhSeventeenFuture.seventh75]

#print axioms source_fibres
#print axioms scalar67_disjoint
#print axioms lower69
#print axioms image69_eighth
#print axioms image70_eighth
#print axioms image71_eighth
#print axioms image72_seventh
#print axioms first_bounds
#print axioms first_ports
#print axioms late_forbidden_values
#print axioms twelve_zero_future_values
#print axioms thirteen_zero_zero_future_values
end W20ScalarT240.Terminal69SixSeventhColumnRefined
