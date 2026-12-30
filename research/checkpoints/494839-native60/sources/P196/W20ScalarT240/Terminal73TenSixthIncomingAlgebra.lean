import P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra

namespace W20ScalarT240.Terminal73TenSixthIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sixth74 (x a : Nat) : Nat := (x+1)%10+(x+a)%10
def sixth75 (u b : Nat) : Nat := u%10+2+(u+b)/10
def sixth76 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
abbrev fifth77 := Terminal76OneSixthNextFifth.fifth77

theorem image73 (x a : Nat) :
    (step 73 [11,12,15,13,10,x] a).getD 5 0=sixth74 x a := by
  rfl

theorem image74 (u b : Nat) (hu : u≤18) (hb : b≤1) :
    (step 74 [4,6,12,8,2,u] b).getD 5 0=sixth75 u b := by
  change u%10+(2+(u+b)/10)%10=u%10+2+(u+b)/10
  have quotient : (u+b)/10≤1 := by omega
  omega

theorem image75 (v c : Nat) :
    (step 75 [10,10,9,11,10,v] c).getD 5 0=sixth76 v c := by
  rfl

def IncomingPort (x u v w r a c d : Nat) : Prop :=
  ((((x=10 ∧ a=0 ∧ u=1) ∨ (x=14 ∧ a=1 ∧ u=10)) ∧
      v=3 ∧ c=1 ∧ w=8 ∧ r=9)) ∨
  ((((x=12 ∧ a=1 ∧ u=6) ∨ (x=17 ∧ a=0 ∧ u=15)) ∧
      v=8 ∧ w=17+c ∧ r=9+c)) ∨
  ((((x=10 ∧ a=1 ∧ u=2) ∨ (x=15 ∧ a=0 ∧ u=11)) ∧
      v=4 ∧ c=0 ∧ w=9 ∧ r=10+d)) ∨
  ((((x=13 ∧ a=0 ∧ u=7) ∨ (x=17 ∧ a=1 ∧ u=16)) ∧
      v=9 ∧ c=0 ∧ w=9 ∧ r=10+d))

/-- New phase73-to76 incoming implication, with both actual cut5 gates. -/
theorem incoming_certificate : ∀ (x : Fin 19) (a b c d : Fin 2),
    (x.val+a.val)/10=1 →
    (sixth75 (sixth74 x.val a.val) b.val+c.val)/10=0 →
    fifth77 (sixth76 (sixth75 (sixth74 x.val a.val) b.val) c.val) d.val∈[9,10,11] →
    IncomingPort x.val (sixth74 x.val a.val)
      (sixth75 (sixth74 x.val a.val) b.val)
      (sixth76 (sixth75 (sixth74 x.val a.val) b.val) c.val)
      (fifth77 (sixth76 (sixth75 (sixth74 x.val a.val) b.val) c.val) d.val)
      a.val c.val d.val := by
  intro x a b c d
  have xv : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  have av : a.val=0 ∨ a.val=1 := by
    have bound := a.isLt
    omega
  have bv : b.val=0 ∨ b.val=1 := by
    have bound := b.isLt
    omega
  have cv : c.val=0 ∨ c.val=1 := by
    have bound := c.isLt
    omega
  have dv : d.val=0 ∨ d.val=1 := by
    have bound := d.isLt
    omega
  rcases xv with xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq | xeq <;>
    rcases av with aeq | aeq <;>
    rcases bv with beq | beq <;>
    rcases cv with ceq | ceq <;>
    rcases dv with deq | deq <;>
    simp only [xeq,aeq,beq,ceq,deq,IncomingPort] <;> decide +kernel

theorem source_values (x u v w r a c d : Nat)
    (selected : IncomingPort x u v w r a c d) :
    x∈[10,12,13,14,15,17] := by
  unfold IncomingPort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem phase76_values (x u v w r a c d : Nat) (hc : c≤1)
    (selected : IncomingPort x u v w r a c d) :
    w∈[8,9,17,18] := by
  unfold IncomingPort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms image73
#print axioms image74
#print axioms image75
#print axioms incoming_certificate
#print axioms source_values
#print axioms phase76_values
end W20ScalarT240.Terminal73TenSixthIncoming
