import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal76OneSixthNextFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fifth77 (n a : Nat) : Nat := n%10+1+(n+a)/10
def fifth78 (r b : Nat) : Nat := r%10+(r+b)%10
def fifth79 (s c : Nat) : Nat := (s+1)%10+1+(s+c)/10
def nextFifth (t d : Nat) : Nat := (t+1)%10+(t+d)%10

theorem image76 : ∀ (n : Fin 19) (a : Fin 2),
    (step 76 [1,2,0,4,1,n.val] a.val).take 5=
      [3,2,4,5,fifth77 n.val a.val] := by
  decide +kernel

theorem image77 : ∀ (r : Fin 19) (b : Fin 2),
    (r.val+b.val)/10=1 →
    (step 77 [3,2,4,5,r.val] b.val).take 5=
      [7,4,8,11,fifth78 r.val b.val] := by
  decide +kernel

/-- The fixed fourth source entry11 carries into the fifth low digit. -/
theorem image78 : ∀ (s : Fin 19) (c : Fin 2),
    (step 78 [7,4,8,11,s.val] c.val).take 5=
      [8,11,12,10,fifth79 s.val c.val] := by
  decide +kernel

theorem image79 : ∀ (t : Fin 19) (d : Fin 2),
    (t.val+d.val)/10=0 →
    step 79 [8,11,12,10,t.val] d.val=
      [17,3,6,1,nextFifth t.val d.val] := by
  decide +kernel

def Flow (r s t z b c d : Nat) : Prop :=
  (r=9 ∧ s=9 ∧ b=1 ∧ c=1 ∧ t=2 ∧ z=5+d) ∨
  (r=10 ∧ s=0 ∧ b=0 ∧ t=2 ∧ z=5+d) ∨
  (r=11 ∧ s=2 ∧ b=0 ∧ t=4 ∧ d=1 ∧ z=10) ∨
  (r=11 ∧ s=3 ∧ b=1 ∧ t=5 ∧ d=0 ∧ z=11)

def Gate (n a b c d : Nat) : Prop :=
  (fifth77 n a+b)/10=1 ∧
  (fifth79 (fifth78 (fifth77 n a) b) c+d)/10=0 ∧
  nextFifth (fifth79 (fifth78 (fifth77 n a) b) c) d∈
    [1,2,5,6,10,11,14,15]

/-- This is the new304-input late-column implication only. -/
theorem flow_certificate : ∀ (n : Fin 19) (a b c d : Fin 2),
    Gate n.val a.val b.val c.val d.val →
    Flow (fifth77 n.val a.val)
      (fifth78 (fifth77 n.val a.val) b.val)
      (fifth79 (fifth78 (fifth77 n.val a.val) b.val) c.val)
      (nextFifth (fifth79 (fifth78 (fifth77 n.val a.val) b.val) c.val) d.val)
      b.val c.val d.val := by
  unfold Gate Flow
  decide +kernel

theorem next_values (r s t z : Nat) (b c d : Fin 2)
    (selected : Flow r s t z b.val c.val d.val) :
    z∈[5,6,10,11] := by
  have db := d.isLt
  unfold Flow at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms image76
#print axioms image77
#print axioms image78
#print axioms image79
#print axioms flow_certificate
#print axioms next_values
end W20ScalarT240.Terminal76OneSixthNextFifth
