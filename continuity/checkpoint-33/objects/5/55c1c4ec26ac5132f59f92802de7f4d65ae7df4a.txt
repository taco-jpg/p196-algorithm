import P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra

namespace W20ScalarT240.Terminal69FiveFourteenEarlyContradiction
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ninth70 (s a : Nat) : Nat := (s+1)%10+(s+a)%10
def ninth71 (s a : Nat) : Nat := s%10+(8+(s+a)/10)%10
def ninth72 (s a : Nat) : Nat := (s+1)%10+(s+a)%10
def eighth73 (s a : Nat) : Nat := s%10+(2+(s+a)/10)%10

theorem image69_ninth (s a : Nat) :
    (step 69 [12,10,1,2,11,9,5,14,s] a).getD 8 0=ninth70 s a := by
  rfl

theorem image70_ninth (s a : Nat) :
    (step 70 [5,1,3,5,2,9,12,8,s] a).getD 8 0=ninth71 s a := by
  rfl

theorem image71_ninth (s a : Nat) :
    (step 71 [13,6,4,8,7,12,2,11,s] a).getD 8 0=ninth72 s a := by
  rfl

theorem image72_eighth (s a : Nat) :
    (step 72 [7,13,8,16,15,4,6,2,s] a).getD 7 0=eighth73 s a := by
  rfl

theorem fourteen_shape (r a u v c w : Nat)
    (port : Terminal69FiveSeventhColumnRefined.RawEarlyPort r a u v c w)
    (fourteen : r=14) (zero : c=0) :
    a=0 ∧ u=8 ∧ v=11 ∧ w=2 := by
  unfold Terminal69FiveSeventhColumnRefined.RawEarlyPort at port
  omega

theorem first_bounds (s a : Nat) (ha : a≤1) (gate : (s+a)/10=0) :
    1≤ninth70 s a ∧ ninth70 s a≤18 := by
  have total : s+a<10 := by omega
  have hs : s≤9 := by omega
  by_cases nine : s=9
  · have zero : a=0 := by omega
    subst s
    subst a
    decide
  · have next_small : s+1<10 := by omega
    unfold ninth70
    rw [Nat.mod_eq_of_lt next_small,Nat.mod_eq_of_lt total]
    omega

theorem middle_rigid (u b v c : Nat)
    (hu1 : 1≤u) (hu18 : u≤18) (hb : b≤1) (hc : c≤1)
    (image : v=ninth71 u b) (gate : (v+c)/10=0) :
    v=9 ∧ c=0 := by
  have upper : v≤9 := by omega
  have quotient : (u+b)/10≤1 := by omega
  have high_small : 8+(u+b)/10<10 := by omega
  change v=u%10+(8+(u+b)/10)%10 at image
  rw [Nat.mod_eq_of_lt high_small] at image
  by_cases small : u<10
  · rw [Nat.mod_eq_of_lt small] at image
    omega
  · have one : (u+b)/10=1 := by omega
    rw [one] at image
    omega

theorem final_value (a : Nat) (ha : a≤1) :
    eighth73 9 a=11+a := by
  have values : a=0 ∨ a=1 := by omega
  rcases values with rfl | rfl <;> rfl

theorem early_rigid
    (s69 s70 s71 s72 s73 a69 a70 a71 a72 : Nat)
    (ha69 : a69≤1) (ha70 : a70≤1) (ha71 : a71≤1) (ha72 : a72≤1)
    (gate69 : (s69+a69)/10=0)
    (gate71 : (s71+a71)/10=0)
    (image69 : s70=ninth70 s69 a69)
    (image70 : s71=ninth71 s70 a70)
    (image71 : s72=ninth72 s71 a71)
    (image72 : s73=eighth73 s72 a72) :
    s71=9 ∧ a71=0 ∧ s72=9 ∧ s73=11+a72 := by
  have first := first_bounds s69 a69 ha69 gate69
  rw [←image69] at first
  have middle := middle_rigid s70 a70 s71 a71
    first.1 first.2 ha70 ha71 image70 gate71
  have next : s72=9 := by
    simpa only [middle.1,middle.2,ninth72] using image71
  have last : s73=11+a72 := by
    rw [next] at image72
    exact image72.trans (final_value a72 ha72)
  exact ⟨middle.1,middle.2,next,last⟩

theorem early_contradiction
    (s69 s70 s71 s72 s73 a69 a70 a71 a72 : Nat)
    (ha69 : a69≤1) (ha70 : a70≤1) (ha71 : a71≤1) (ha72 : a72≤1)
    (gate69 : (s69+a69)/10=0)
    (gate71 : (s71+a71)/10=0) (upper73 : s73≤9)
    (image69 : s70=ninth70 s69 a69)
    (image70 : s71=ninth71 s70 a70)
    (image71 : s72=ninth72 s71 a71)
    (image72 : s73=eighth73 s72 a72) : False := by
  have rigid := early_rigid s69 s70 s71 s72 s73 a69 a70 a71 a72
    ha69 ha70 ha71 ha72 gate69 gate71 image69 image70 image71 image72
  omega

#print axioms image69_ninth
#print axioms image70_ninth
#print axioms image71_ninth
#print axioms image72_eighth
#print axioms fourteen_shape
#print axioms first_bounds
#print axioms middle_rigid
#print axioms final_value
#print axioms early_rigid
#print axioms early_contradiction
end W20ScalarT240.Terminal69FiveFourteenEarlyContradiction
