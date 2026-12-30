import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenSixPorts
open Terminal65ThirteenEightTenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def Rows (a b c d : Fin 2) : Prop :=
  row66 6 a=[11,6,18,0,13+a.val] ∧
    row67 6 a b=[11,8,15,9,4+a.val] ∧
    row68 6 a b c=[3,18,10,9,9+2*a.val+c.val] ∧
    ((9+2*a.val+c.val+d.val)/10=1 →
      row69 6 a b c d=[12,10,1,2*a.val+c.val])

private noncomputable instance (a b c d : Fin 2) : Decidable (Rows a b c d) := by
  unfold Rows
  infer_instance

private theorem checked : ∀ (a b c d : Fin 2), Rows a b c d := by
  decide +kernel

theorem literal_rows (a b c d : Fin 2) :
    row66 6 a=[11,6,18,0,13+a.val] ∧
    row67 6 a b=[11,8,15,9,4+a.val] ∧
    row68 6 a b c=[3,18,10,9,9+2*a.val+c.val] ∧
    ((9+2*a.val+c.val+d.val)/10=1 →
      row69 6 a b c d=[12,10,1,2*a.val+c.val]) :=
  checked a b c d

def Ports (a c d : Nat) : Prop :=
  (a=0 ∧ c=0 ∧ d=1) ∨ (a=0 ∧ c=1) ∨ (a=1 ∧ c=0)

theorem carry_ports (a c d : Nat) (ha : a≤1) (hc : c≤1) (hd : d≤1)
    (sum : a+c≤1) (gate : (9+2*a+c+d)/10=1) : Ports a c d := by
  unfold Ports
  omega

theorem zero_cut5_control :
    row66 6 0=[11,6,18,0,13] ∧
    row67 6 0 0=[11,8,15,9,4] ∧
    row68 6 0 0 0=[3,18,10,9,9] ∧
    row69 6 0 0 0 1=[12,10,1,0] ∧
    (9+1)/10=1 := by
  decide +kernel

#print axioms literal_rows
#print axioms carry_ports
#print axioms zero_cut5_control

end W20ScalarT240.Terminal65ThirteenEightTenSixPorts
