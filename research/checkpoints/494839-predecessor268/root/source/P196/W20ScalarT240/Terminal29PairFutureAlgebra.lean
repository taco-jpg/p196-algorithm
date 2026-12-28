import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! The generic head gate retains the extra [17,18] branch. Its removal
requires the separate actual phase28 prefix bound. -/
namespace W20ScalarT240.Terminal29PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,v.val] a.val).take 2
def row31 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 v a) b.val).take 2
def row32 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 v a b) c.val).take 2
def row33 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 v a b c) d.val).take 1

def PairProfile (v a c : Nat) : Prop :=
  (v=11 ∧ a=1 ∧ c=1) ∨ (v=16 ∧ a=0 ∧ c=1) ∨ (v=18 ∧ a=1 ∧ c=0)

def PairEntry (q : List Nat) (a : Nat) : Prop :=
  (q=[17,11] ∧ a=1) ∨ (q=[17,16] ∧ a=0) ∨ (q=[17,18] ∧ a=1)

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  PairProfile v.val a.val c.val ∧
  row30 v a=[15,if v.val=11 then 4 else if v.val=16 then 13 else 18] ∧
  row31 v a b=[8,if v.val=18 then 15 else 10] ∧
  row32 v a b c=[18,if v.val=18 then 10 else 1] ∧
  row33 v a b c d=[10]

private instance (v a c : Nat) : Decidable (PairProfile v a c) := by
  unfold PairProfile
  infer_instance

private instance (q : List Nat) (a : Nat) : Decidable (PairEntry q a) := by
  unfold PairEntry
  infer_instance

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row30 v a)=15 →
  headDigit (row32 v a b c)=18 →
  headDigit (row33 v a b c d)=10 →
  RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

theorem narrow_gate_counterexample :
    row30 18 1=[15,18] ∧ row31 18 1 0=[8,15] ∧
    row32 18 1 0 0=[18,10] ∧ row33 18 1 0 0 0=[10] ∧
    ¬((18 : Nat)=16-5*(1 : Nat)) := by
  decide +kernel

theorem step28_prefix (x d : Nat) (hx : x≤18) (hd : d≤1) :
    step 28 [9,7,x] d=[17,x%10+7+(x+d)/10] := by
  change [8+(9+(7+(x+d)/10)/10)%10,
    x%10+(7+(x+d)/10)%10]=[17,x%10+7+(x+d)/10]
  have hq : (x+d)/10≤1 := by omega
  have h0 : 8+(9+(7+(x+d)/10)/10)%10=17 := by omega
  have h1 : x%10+(7+(x+d)/10)%10=x%10+7+(x+d)/10 := by omega
  rw [h0,h1]

theorem step28_second_bound (x d : Nat) (hx : x≤18) (hd : d≤1) :
    x%10+7+(x+d)/10≤17 := by
  have hq : (x+d)/10≤1 := by omega
  have hr : x%10<10 := Nat.mod_lt x (by decide)
  omega

#print axioms step28_prefix
#print axioms step28_second_bound
#print axioms certificate
#print axioms narrow_gate_counterexample
end W20ScalarT240.Terminal29PairFuture
