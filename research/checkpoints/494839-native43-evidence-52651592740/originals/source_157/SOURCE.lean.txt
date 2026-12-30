import P196.W20ScalarT240.Terminal33SevenTwelveEightFiveFutureAlgebra

namespace W20ScalarT240.Terminal33SevenTwelveEightFiveRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def middle5 (u a : Nat) : Nat := (u+1)%10+8+(u+a)/10
def next5 (v b : Nat) : Nat := v%10+(v+b)%10
def last4 (k w d : Nat) : Nat := (w+1)%10+7+k+(w+d)/10

def row39 (u a : Nat) : List Nat :=
  (step 38 [6,3,9,18,u] a).take 5
def row40 (v b : Nat) : List Nat :=
  (step 39 [10,9,13,8,v] b).take 5
def row41 (k w d : Nat) : List Nat :=
  (step 40 [2,0,7,17+k,w] d).take 4

theorem row39_literal : ∀ u : Fin 19, ∀ a : Fin 2,
    row39 u.val a.val=[10,9,13,8,middle5 u.val a.val] := by
  decide +kernel

theorem row40_literal : ∀ v : Fin 19, ∀ b : Fin 2,
    row40 v.val b.val=[2,0,7,17+(v.val+b.val)/10,next5 v.val b.val] := by
  decide +kernel

theorem row41_literal : ∀ k : Fin 2, ∀ w : Fin 19, ∀ d : Fin 2,
    row41 k.val w.val d.val=[2,7,15+k.val,last4 k.val w.val d.val] := by
  decide +kernel

theorem middle5_bounds (u a : Nat) (ub : u≤18) (ab : a≤1) :
    8≤middle5 u a ∧ middle5 u a≤18 := by
  have m : (u+1)%10<10 := Nat.mod_lt _ (by decide)
  have q : (u+a)/10≤1 := by omega
  unfold middle5
  omega

theorem next5_bound (v b : Nat) : next5 v b≤18 := by
  have p : v%10<10 := Nat.mod_lt _ (by decide)
  have q : (v+b)%10<10 := Nat.mod_lt _ (by decide)
  unfold next5
  omega

theorem large_next (v b d : Nat) (lower : 8≤v) (bb : b≤1) (db : d≤1)
    (gate : (v+b)/10=0) : 15≤last4 0 (next5 v b) d := by
  have small : v+b<10 := by omega
  have vm : v%10=v := Nat.mod_eq_of_lt (by omega)
  have vbm : (v+b)%10=v+b := Nat.mod_eq_of_lt small
  have exact_w : next5 v b=2*v+b := by
    unfold next5
    rw [vm,vbm]
    omega
  have bounds : 16≤next5 v b ∧ next5 v b≤18 := by
    rw [exact_w]
    omega
  have quotient : (next5 v b+d)/10=1 := by omega
  have residue : (next5 v b+1)%10=next5 v b-9 := by omega
  unfold last4
  rw [quotient,residue]
  omega

theorem late_fifteen_ports (k a b c h : Nat) (q43 q44 q45 : List Nat)
    (kb : k≤1)
    (p : Terminal41TripleFuture.TailProfile 1 0 (15+k) a b c h q43 q44 q45) :
    k=0 ∧ a=0 := by
  rcases p with low | high | other
  · have choices:=low.2.2.2.1
    omega
  · have choices:=high.2.2.2.1
    omega
  · have impossible:=other.1
    omega

theorem eight_high_row :
    Terminal33SevenTwelveEightFiveFuture.row38 8 1=[6,3,9,18] := by
  rfl

theorem reduced_selection (t a c x : Nat)
    (p : Terminal33SevenTwelveEightFiveFuture.Selection t a c x)
    (not_high : ¬(t=8 ∧ a=1)) :
    a=0 ∧ ((t=7 ∧ x=9+c) ∨ (t=8 ∧ c=1 ∧ x=14)) := by
  rcases p with low | mid | high
  · exact ⟨low.2.1,Or.inl ⟨low.1,low.2.2⟩⟩
  · exact ⟨mid.2.1,Or.inr ⟨mid.1,mid.2.2⟩⟩
  · exact False.elim (not_high ⟨high.1,high.2.1⟩)

theorem reduced_values (t c x : Nat) (cb : c≤1)
    (p : (t=7 ∧ x=9+c) ∨ (t=8 ∧ c=1 ∧ x=14)) :
    x=9 ∨ x=10 ∨ x=14 := by
  omega

#print axioms row39_literal
#print axioms row40_literal
#print axioms row41_literal
#print axioms middle5_bounds
#print axioms next5_bound
#print axioms large_next
#print axioms late_fifteen_ports
#print axioms reduced_selection
#print axioms reduced_values
end W20ScalarT240.Terminal33SevenTwelveEightFiveRefined
