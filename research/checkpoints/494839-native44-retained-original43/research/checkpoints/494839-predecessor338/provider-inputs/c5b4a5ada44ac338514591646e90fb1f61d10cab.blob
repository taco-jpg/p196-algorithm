import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenSevenFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,w.val] a.val).take 4
def row67 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 w a) b.val).take 4
def row68 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 w a b) c.val).take 4
def row69 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 w a b c) d.val).take 3

def ElevenProfile (w a c : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  ((w=3 ∧ a=0) ∨ (w=7 ∧ a=1)) ∧ c=1 ∧
  q66=[11,6,15,6+9*a] ∧ q67=[11,8,12,12] ∧
  q68=[3,18,5,6] ∧ q69=[12,14,11]

private instance (w a c : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (ElevenProfile w a c q66 q67 q68 q69) := by
  unfold ElevenProfile
  infer_instance

def ThirteenProfile (w a c : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  ((w=3 ∧ a=1) ∨ (w=8 ∧ a=0)) ∧ c=1 ∧
  q66=[11,6,15,16-9*a] ∧ q67=[11,8,12,13] ∧
  q68=[3,18,5,8] ∧ q69=[12,14,13]

private instance (w a c : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (ThirteenProfile w a c q66 q67 q68 q69) := by
  unfold ThirteenProfile
  infer_instance

def TrapProfile (w a c d : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  ((w=4 ∧ a=0) ∨ (w=8 ∧ a=1)) ∧ c=0 ∧ d=1 ∧
  q66=[11,6,15,8+9*a] ∧ q67=[11,8,12,14] ∧
  q68=[3,18,5,9] ∧ q69=[12,14,15]

private instance (w a c d : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (TrapProfile w a c d q66 q67 q68 q69) := by
  unfold TrapProfile
  infer_instance

def Profile (w a c : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  ElevenProfile w a c q66 q67 q68 q69 ∨
  ThirteenProfile w a c q66 q67 q68 q69

private instance (w a c : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (Profile w a c q66 q67 q68 q69) := by
  unfold Profile
  infer_instance

def RawProfile (w a c d : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  Profile w a c q66 q67 q68 q69 ∨
  TrapProfile w a c d q66 q67 q68 q69

private instance (w a c d : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (RawProfile w a c d q66 q67 q68 q69) := by
  unfold RawProfile
  infer_instance

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row67 w a b).getD 3 0+c.val)/10=1 →
  (row69 w a b c d).getD 2 0∈[11,13,15,17] →
  RawProfile w.val a.val c.val d.val
    (row66 w a) (row67 w a b) (row68 w a b c) (row69 w a b c d)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate w a b c d := by
  decide +kernel

/-- This new local image retains the trap arm for the actual moving68
adapter. No independent choice of a later row or inlet is made. -/
theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (last : ((row67 w a b).getD 3 0+c.val)/10=1)
    (future : (row69 w a b c d).getD 2 0∈[11,13,15,17]) :
    RawProfile w.val a.val c.val d.val
      (row66 w a) (row67 w a b) (row68 w a b c) (row69 w a b c d) :=
  checked w a b c d first last future

theorem profile_ports (w a c : Nat) (q66 q67 q68 q69 : List Nat)
    (h : Profile w a c q66 q67 q68 q69) :
    ((w=3 ∧ a=0) ∨ (w=7 ∧ a=1) ∨ (w=3 ∧ a=1) ∨ (w=8 ∧ a=0)) ∧
    c=1 ∧ (q69=[12,14,11] ∨ q69=[12,14,13]) := by
  rcases h with ⟨source,hc,_,_,_,h69⟩ | ⟨source,hc,_,_,_,h69⟩
  · rcases source with h | h
    · exact ⟨Or.inl h,hc,Or.inl h69⟩
    · exact ⟨Or.inr (Or.inl h),hc,Or.inl h69⟩
  · rcases source with h | h
    · exact ⟨Or.inr (Or.inr (Or.inl h)),hc,Or.inr h69⟩
    · exact ⟨Or.inr (Or.inr (Or.inr h)),hc,Or.inr h69⟩

theorem trap_low_port : ∀ l : Fin 2, (norm [3,18,5,9] l.val).2=0 := by
  decide +kernel

#print axioms certificate
#print axioms profile_ports
#print axioms trap_low_port
end W20ScalarT240.Terminal65ThirteenSevenFourth
