import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra
import P196.W20ScalarT240.Terminal69OneFourthAlgebra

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

def sixth67 (u b : Nat) : Nat :=
  (u+1)%10+(13+(u+b)/10)%10
def sixth68 (v c : Nat) : Nat := v%10+(v+c)%10
def fifth69 (w d : Nat) : Nat :=
  (w+1)%10+(10+(w+d)/10)%10

theorem sixth67_image (u b : Nat) :
    ((Terminal76Boundary.step 66 [11,6,18,0,13,u] b).take 6).getD 5 0=
      sixth67 u b := by
  rfl

theorem sixth68_image (v c : Nat) :
    ((Terminal76Boundary.step 67 [11,8,15,9,4,v] c).take 6).getD 5 0=
      sixth68 v c := by
  rfl

theorem fifth69_image (w d : Nat) :
    ((Terminal76Boundary.step 68 [3,18,10,9,10,w] d).take 5).getD 4 0=
      fifth69 w d := by
  rfl

theorem sixth67_upper (u b : Nat) (hu : u≤18) (hb : b≤1) :
    sixth67 u b≤13 := by
  have quotient : (u+b)/10≤1 := by omega
  have digit : (13+(u+b)/10)%10=3+(u+b)/10 := by omega
  unfold sixth67
  rw [digit]
  have low := Nat.mod_lt (u+1) (by decide : 0<10)
  omega

theorem one_arm_upper (v c d : Nat) (hv : v≤13) (hc : c≤1) (hd : d≤1)
    (gate : (v+c)/10=1) : fifth69 (sixth68 v c) d≤8 := by
  have lower : 9≤v := by omega
  by_cases nine : v=9
  · have cone : c=1 := by omega
    subst v c
    change fifth69 9 d≤8
    have quotient : (9+d)/10=d := by omega
    have digit : (10+d)%10=d := by omega
    simp only [fifth69,quotient,digit]
    omega
  · have vm : v%10=v-10 := by omega
    have vcm : (v+c)%10=v+c-10 := by omega
    have upper : sixth68 v c≤7 := by
      unfold sixth68
      rw [vm,vcm]
      omega
    have quotient : (sixth68 v c+d)/10=0 := by omega
    have digit : (sixth68 v c+1)%10=sixth68 v c+1 :=
      Nat.mod_eq_of_lt (by omega)
    calc
      fifth69 (sixth68 v c) d=sixth68 v c+1 := by
        simp only [fifth69,quotient,digit,Nat.add_zero,Nat.mod_self]
      _ ≤8 := by omega

private theorem one_zero_checked : ∀ (b c d : Fin 2),
    (Terminal69OneFourth.row73 1 0 b c d).getD 2 0=9+c.val := by
  decide +kernel

theorem one_zero_target (b c d : Fin 2) :
    (Terminal69OneFourth.row73 1 0 b c d).getD 2 0=9+c.val :=
  one_zero_checked b c d

#print axioms literal_rows
#print axioms carry_ports
#print axioms zero_cut5_control
#print axioms sixth67_image
#print axioms sixth68_image
#print axioms fifth69_image
#print axioms sixth67_upper
#print axioms one_arm_upper
#print axioms one_zero_target

end W20ScalarT240.Terminal65ThirteenEightTenSixPorts
