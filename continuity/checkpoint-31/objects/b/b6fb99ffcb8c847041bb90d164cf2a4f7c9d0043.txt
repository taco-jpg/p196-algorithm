import P196.W20ScalarT240.Terminal67EightSeventhIncomingAlgebra

namespace W20ScalarT240.Terminal65EightSeventhIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev seventh66 := Terminal67EightSeventhIncoming.seventh68
abbrev seventh67 := Terminal67EightSeventhIncoming.sixth69

theorem image65 (p a : Nat) :
    (step 65 [5,17,11,12,9,8,p] a).getD 6 0=seventh66 p a := by
  rfl

theorem image66 (q b : Nat) (hq : q≤18) (hb : b≤1) :
    (step 66 [11,15,4,5,9,18,q] b).getD 6 0=seventh67 q b := by
  change (q+1)%10+(18+(q+b)/10)%10=(q+1)%10+8+(q+b)/10
  have quotient : (q+b)/10≤1 := by omega
  omega

def IncomingPort (p a q b r : Nat) : Prop :=
  (p=9 ∧ a=1 ∧ q=9 ∧ b=1 ∧ r=9) ∨
  (p=10 ∧ a=0 ∧ q=0 ∧ r=9) ∨
  (p=14 ∧ a=1 ∧ q=9 ∧ b=1 ∧ r=9) ∨
  (p=10 ∧ a=1 ∧ q=1 ∧ r=10) ∨
  (p=15 ∧ a=0 ∧ q=10 ∧ r=10) ∨
  (p=12 ∧ a=1 ∧ q=5 ∧ r=14) ∨
  (p=17 ∧ a=0 ∧ q=14 ∧ r=14)

theorem incoming_certificate : ∀ (p : Fin 19) (a b : Fin 2),
    (p.val+a.val)/10=1 →
    seventh67 (seventh66 p.val a.val) b.val∈[9,10,14] →
    IncomingPort p.val a.val (seventh66 p.val a.val) b.val
      (seventh67 (seventh66 p.val a.val) b.val) := by
  unfold IncomingPort
  decide +kernel

theorem source_values (p a q b r : Nat) (selected : IncomingPort p a q b r) :
    p∈[9,10,12,14,15,17] ∧ q∈[0,1,5,9,10,14] := by
  unfold IncomingPort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms image65
#print axioms image66
#print axioms incoming_certificate
#print axioms source_values
end W20ScalarT240.Terminal65EightSeventhIncoming
