import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFutureAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ninth60 (t g : Nat) : Nat := (t+1)%10+(t+g)%10
def eighth61 (u d : Nat) : Nat := u%10+((u+d)/10)%10

theorem ninth60_image (t g : Nat) :
    ((step 59 [15,16,14,13,7,15,7,10,t] g).take 9).getD 8 0=
      ninth60 t g := by
  rfl

theorem eighth61_image (u d : Nat) :
    ((step 60 [11,14,10,7,16,10,16,0,u] d).take 8).getD 7 0=
      eighth61 u d := by
  change (u+0)%10+(0+(u+d)/10)%10=u%10+((u+d)/10)%10
  simp only [Nat.add_zero,Nat.zero_add]

def row66 (i : Fin 3) (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,10,8,9+i.val] a.val).take 6
def row67 (i : Fin 3) (a b : Fin 2) : List Nat :=
  (step 66 (row66 i a) b.val).take 6
def row68 (i : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 i a b) c.val).take 6
def row69 (i : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 i a b c) d.val).take 5

def Raw65Port (t a b c d u v w z : Nat) : Prop :=
  (t=9 ∧ a=1 ∧ b=0 ∧ u=9 ∧ v=8 ∧ w=17+c ∧ z=8+c) ∨
  (t=9 ∧ a=1 ∧ b=1 ∧ c=0 ∧ d=1 ∧ u=9 ∧ v=9 ∧ w=9 ∧ z=0) ∨
  (t=10 ∧ a=0 ∧ c=0 ∧ d=1 ∧ u=0 ∧ v=9 ∧ w=9 ∧ z=0)

def Small65Port (t a b c d u v w z : Nat) : Prop :=
  (t=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧ u=9 ∧ v=8 ∧ w=18 ∧ z=9) ∨
  (t=9 ∧ a=1 ∧ b=1 ∧ c=0 ∧ d=1 ∧ u=9 ∧ v=9 ∧ w=9 ∧ z=0) ∨
  (t=10 ∧ a=0 ∧ c=0 ∧ d=1 ∧ u=0 ∧ v=9 ∧ w=9 ∧ z=0)

private def Gate (i : Fin 3) (a b c d : Fin 2) : Prop :=
  (9+i.val+a.val)/10=1 →
  ((row67 i a b).getD 5 0+c.val)/10=0 →
  ((row68 i a b c).getD 5 0+d.val)/10=1 →
  Raw65Port (9+i.val) a.val b.val c.val d.val
    ((row66 i a).getD 5 0) ((row67 i a b).getD 5 0)
    ((row68 i a b c).getD 5 0) ((row69 i a b c d).getD 4 0) ∧
    (row66 i a).take 5=[11,6,18,0,18] ∧
    (row67 i a b).take 5=[11,8,15,9,9] ∧
    (row68 i a b c).take 5=[3,18,10,9,9] ∧
    (row69 i a b c d).take 4=[12,10,1,0]

private noncomputable instance (i : Fin 3) (a b c d : Fin 2) :
    Decidable (Gate i a b c d) := by
  unfold Gate Raw65Port
  infer_instance

private theorem checked : ∀ i : Fin 3, ∀ a b c d : Fin 2, Gate i a b c d := by
  decide +kernel

theorem small65_raw (i : Fin 3) (a b c d : Fin 2)
    (first : (9+i.val+a.val)/10=1)
    (third : ((row67 i a b).getD 5 0+c.val)/10=0)
    (fourth : ((row68 i a b c).getD 5 0+d.val)/10=1) :
    Raw65Port (9+i.val) a.val b.val c.val d.val
      ((row66 i a).getD 5 0) ((row67 i a b).getD 5 0)
      ((row68 i a b c).getD 5 0) ((row69 i a b c d).getD 4 0) ∧
      (row66 i a).take 5=[11,6,18,0,18] ∧
      (row67 i a b).take 5=[11,8,15,9,9] ∧
      (row68 i a b c).take 5=[3,18,10,9,9] ∧
      (row69 i a b c d).take 4=[12,10,1,0] :=
  checked i a b c d first third fourth

theorem small65_refine (t a b c d u v w z : Nat) (hc : c≤1)
    (raw : Raw65Port t a b c d u v w z)
    (trap : u=9 → b=0 → c=0 → False) :
    Small65Port t a b c d u v w z := by
  rcases raw with h | h | h
  · have c1 : c=1 := by
      by_cases c0 : c=0
      · exact False.elim (trap h.2.2.2.1 h.2.2.1 c0)
      · omega
    exact Or.inl ⟨h.1,h.2.1,h.2.2.1,c1,h.2.2.2.1,h.2.2.2.2.1,
      by omega,by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem small65_values (t a b c d u v w z : Nat)
    (h : Small65Port t a b c d u v w z) :
    t∈[9,10] ∧ z∈[0,9] ∧ (t=10 → z=0) := by
  simp only [Small65Port] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem omitted_fifth18_counterexample :
    row66 0 1=[11,6,18,0,18,9] ∧
    row67 0 1 0=[11,8,15,9,9,8] ∧
    row68 0 1 0 1=[3,18,10,9,9,18] ∧
    row69 0 1 0 1 0=[12,10,1,0,9] ∧
    (9+1)/10=1 ∧ (8+1)/10=0 ∧ (18+0)/10=1 := by
  decide +kernel

theorem fifteen_late (d h : Fin 2) (linked : d.val+h.val=1) :
    ninth60 9 0=9 ∧ eighth61 9 d.val=9+d.val ∧
      (9+d.val+h.val)/10=1 := by
  have hd := d.isLt
  have hh := h.isLt
  have casesD : d.val=0 ∨ d.val=1 := by omega
  rcases casesD with hd0 | hd1
  · have hh1 : h.val=1 := by omega
    rw [hd0,hh1]
    exact ⟨rfl,rfl,rfl⟩
  · have hh0 : h.val=0 := by omega
    rw [hd1,hh0]
    exact ⟨rfl,rfl,rfl⟩

theorem future65_join (a c e z b f g u v w r : Nat)
    (port : Terminal56SixSixteenSixteenTwoEightFuture.Port 7 a c e z)
    (small : Small65Port z e b f g u v w r) :
    (a=0 ∧ c=1 ∧ e=1 ∧ z=9) ∨
    (a=1 ∧ c=0 ∧ e=0 ∧ z=10) := by
  simp only [Terminal56SixSixteenSixteenTwoEightFuture.Port] at port
  simp only [Small65Port] at small
  omega

#print axioms ninth60_image
#print axioms eighth61_image
#print axioms small65_raw
#print axioms small65_refine
#print axioms small65_values
#print axioms omitted_fifth18_counterexample
#print axioms fifteen_late
#print axioms future65_join
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate
