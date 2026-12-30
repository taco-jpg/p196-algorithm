import P196.W20ScalarT240.Terminal73SixteenFourthPortsAlgebra

namespace W20ScalarT240.Terminal73SixteenResidual
open Terminal76Boundary Terminal73SixteenFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Residual (b c d e f g : Fin 2) : Prop :=
  c.val=0 ∧ e.val=0 ∧ g.val=d.val ∧
  row74 18 1=[4,6,14,18] ∧
  row75 18 1 b=[10,10,11,14] ∧
  row76 18 1 b c=[1,2,4,9] ∧
  row77 18 1 b c d=[3,6,13+d.val] ∧
  row78 18 1 b c d e=[7,13,6+2*d.val] ∧
  row79 18 1 b c d e f=[8,11,10+2*d.val] ∧
  row80 18 1 b c d e f g=[17,3,1+5*d.val]

theorem residual_certificate : ∀ b c d e f g : Fin 2,
    Gate 18 1 b c d e f g → Residual b c d e f g := by
  unfold Gate Residual
  decide +kernel

def row74five (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,16,18,x.val] a.val).take 5

def row75five (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74five x a) b.val).take 5

def FifthGate (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+a.val)/10=1 ∧ ((row75five x a b).getD 4 0+c.val)/10=0

def FifthSelected (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val=9 ∧ a.val=1 ∧ c.val=0 ∧
    row74five x a=[4,6,14,18,0] ∧ row75five x a b=[10,10,11,14,9]) ∨
  (x.val=14 ∧ a.val=0 ∧
    row74five x a=[4,6,14,18,9] ∧
    row75five x a b=[10,10,11,14,8+b.val] ∧
    (b.val=1 → c.val=0))

theorem fifth_certificate : ∀ (x : Fin 19) (a b c : Fin 2),
    FifthGate x a b c → FifthSelected x a b c := by
  unfold FifthGate FifthSelected
  decide +kernel

theorem fifth_values (x : Fin 19) (a b c : Fin 2)
    (selected : FifthSelected x a b c) : x.val=9 ∨ x.val=14 := by
  rcases selected with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

#print axioms residual_certificate
#print axioms fifth_certificate
#print axioms fifth_values
end W20ScalarT240.Terminal73SixteenResidual
