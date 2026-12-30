import P196.W20ScalarT240.Terminal65ThirteenNextAlgebra

namespace W20ScalarT240.Terminal65ThirteenSixFourth
open Terminal65ThirteenNext
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def First (w a : Nat) (q67 q68 q69 : List Nat) : Prop :=
  ((w=2 ∧ a=1) ∨ (w=7 ∧ a=0)) ∧
  q67=[11,8,10,9] ∧ q68=[3,18,1,0] ∧ q69=[12,10,1]
def Second (w a : Nat) (q67 q68 q69 : List Nat) : Prop :=
  ((w=3 ∧ a=0) ∨ (w=7 ∧ a=1)) ∧
  q67=[11,8,10,10] ∧ q68=[3,18,1,2] ∧ q69=[12,10,3]
def Third (w a : Nat) (q67 q68 q69 : List Nat) : Prop :=
  ((w=3 ∧ a=1) ∨ (w=8 ∧ a=0)) ∧
  q67=[11,8,10,11] ∧ q68=[3,18,1,4] ∧ q69=[12,10,5]
def Fourth (w a : Nat) (q67 q68 q69 : List Nat) : Prop :=
  ((w=4 ∧ a=0) ∨ (w=8 ∧ a=1)) ∧
  q67=[11,8,10,12] ∧ q68=[3,18,1,6] ∧ q69=[12,10,7]

private instance (w a : Nat) (q67 q68 q69 : List Nat) :
    Decidable (First w a q67 q68 q69) := by
  unfold First
  infer_instance
private instance (w a : Nat) (q67 q68 q69 : List Nat) :
    Decidable (Second w a q67 q68 q69) := by
  unfold Second
  infer_instance
private instance (w a : Nat) (q67 q68 q69 : List Nat) :
    Decidable (Third w a q67 q68 q69) := by
  unfold Third
  infer_instance
private instance (w a : Nat) (q67 q68 q69 : List Nat) :
    Decidable (Fourth w a q67 q68 q69) := by
  unfold Fourth
  infer_instance

/-- The two unused inlet parameters b,d remain independent actual cuts.
The final displayed quotient records the SAME phase68 cut3. -/
def Profile (w a b c d : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  c=1 ∧ q66=[11,6,13,2*w+a] ∧ (q68.getD 3 0+d)/10=0 ∧
  (First w a q67 q68 q69 ∨ Second w a q67 q68 q69 ∨
   Third w a q67 q68 q69 ∨ Fourth w a q67 q68 q69)

private noncomputable instance (w a b c d : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (Profile w a b c d q66 q67 q68 q69) := by
  unfold Profile
  infer_instance

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row67 6 w a b).getD 3 0+c.val)/10=1 →
  (row69 6 w a b c d).getD 2 0∈[1,3,5,7] →
  Profile w.val a.val b.val c.val d.val
    (row66 6 w a) (row67 6 w a b) (row68 6 w a b c) (row69 6 w a b c d)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate w a b c d := by
  decide +kernel

/-- This new304-cell implication uses the already-selected actual69
second10 family. It does not repeat the accepted69 classification. -/
theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (middle : ((row67 6 w a b).getD 3 0+c.val)/10=1)
    (future : (row69 6 w a b c d).getD 2 0∈[1,3,5,7]) :
    Profile w.val a.val b.val c.val d.val
      (row66 6 w a) (row67 6 w a b) (row68 6 w a b c) (row69 6 w a b c d) :=
  checked w a b c d first middle future

theorem profile_ports (w a b c d : Nat) (q66 q67 q68 q69 : List Nat)
    (h : Profile w a b c d q66 q67 q68 q69) :
    (w,a,q69.getD 2 0)∈
      [(2,1,1),(7,0,1),(3,0,3),(7,1,3),(3,1,5),(8,0,5),(4,0,7),(8,1,7)] := by
  rcases h.2.2.2 with p | p | p | p
  · rcases p with ⟨hw,_,_,hq⟩
    rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hq]
  · rcases p with ⟨hw,_,_,hq⟩
    rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hq]
  · rcases p with ⟨hw,_,_,hq⟩
    rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hq]
  · rcases p with ⟨hw,_,_,hq⟩
    rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hq]

theorem profile_values (w a b c d : Nat) (q66 q67 q68 q69 : List Nat)
    (h : Profile w a b c d q66 q67 q68 q69) : w∈[2,3,4,7,8] := by
  have ports := profile_ports w a b c d q66 q67 q68 q69 h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ports
  rcases ports with p | p | p | p | p | p | p | p <;> simp [p.1]

#print axioms certificate
#print axioms profile_ports
#print axioms profile_values
end W20ScalarT240.Terminal65ThirteenSixFourth
