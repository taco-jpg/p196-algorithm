import P196.W20ScalarT240.Terminal72FourSeventhPreimageAlgebra

namespace W20ScalarT240.Terminal67EightSeventhIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh68 (p a : Nat) : Nat := p%10+(p+a)%10
def sixth69 (q b : Nat) : Nat := (q+1)%10+8+(q+b)/10

theorem image67 (p a : Nat) :
    (step 67 [11,8,10,9,15,8,p] a).getD 6 0=seventh68 p a := by
  rfl

theorem image68 (q b : Nat) (hq : q≤18) (hb : b≤1) :
    (step 68 [3,18,1,0,11,18,q] b).getD 5 0=sixth69 q b := by
  change (q+1)%10+(18+(q+b)/10)%10=(q+1)%10+8+(q+b)/10
  have quotient : (q+b)/10≤1 := by omega
  omega

def IncomingPort (p a q b s : Nat) : Prop :=
  (p=10 ∧ a=0 ∧ q=0 ∧ s=9) ∨
  (p=9 ∧ a=1 ∧ q=9 ∧ b=1 ∧ s=9) ∨
  (p=14 ∧ a=1 ∧ q=9 ∧ b=1 ∧ s=9)

theorem incoming_certificate : ∀ (p : Fin 19) (a b : Fin 2),
    (p.val+a.val)/10=1 →
    sixth69 (seventh68 p.val a.val) b.val∈[4,9] →
    IncomingPort p.val a.val (seventh68 p.val a.val) b.val
      (sixth69 (seventh68 p.val a.val) b.val) := by
  unfold IncomingPort
  decide +kernel

theorem source_values (p a q b s : Nat) (selected : IncomingPort p a q b s) :
    p∈[9,10,14] ∧ q∈[0,9] ∧ s=9 := by
  unfold IncomingPort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem retained_cut68 (p a q b s : Nat) (hb : b≤1)
    (selected : IncomingPort p a q b s) :
    (q=0 ∧ (q+b)/10=0) ∨ (q=9 ∧ b=1 ∧ (q+b)/10=1) := by
  unfold IncomingPort at selected
  omega

#print axioms image67
#print axioms image68
#print axioms incoming_certificate
#print axioms source_values
#print axioms retained_cut68
end W20ScalarT240.Terminal67EightSeventhIncoming
