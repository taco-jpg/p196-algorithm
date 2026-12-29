import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65SeventeenFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (z : Nat) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,17,z,w.val] a.val).take 4
def row67 (z : Nat) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 z w a) b.val).take 4
def row68 (z : Nat) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 z w a b) c.val).take 4
def row69 (z : Nat) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 z w a b c) d.val).take 3

def ElevenSource (w a c z : Nat) : Prop :=
  c=1 ∧ (w,a,z)∈[(12,0,1),(12,1,3),(13,0,5),(13,1,7),
    (16,1,1),(17,0,3),(17,1,5),(18,0,7)]

def SeventeenSource (w a c d z : Nat) : Prop :=
  (c=1 ∧ (w,a,z)∈[(2,1,11),(3,0,13),(7,0,11),(7,1,13)]) ∨
  (c=0 ∧ d=1 ∧ z=15 ∧ ((w=3 ∧ a=1) ∨ (w=8 ∧ a=0)))

private instance (w a c z : Nat) : Decidable (ElevenSource w a c z) := by
  unfold ElevenSource
  infer_instance
private instance (w a c d z : Nat) : Decidable (SeventeenSource w a c d z) := by
  unfold SeventeenSource
  infer_instance

private def ElevenGate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=1 →
  ((row67 11 w a b).getD 3 0+c.val)/10=1 →
  (row69 11 w a b c d).getD 2 0∈[1,3,5,7] →
  ElevenSource w.val a.val c.val ((row69 11 w a b c d).getD 2 0)

private def SeventeenGate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row67 17 w a b).getD 3 0+c.val)/10=1 →
  (row69 17 w a b c d).getD 2 0∈[11,13,15,17] →
  SeventeenSource w.val a.val c.val d.val ((row69 17 w a b c d).getD 2 0) ∧
  (((row69 17 w a b c d).getD 2 0=15) →
    row68 17 w a b c=[3,18,5,9] ∧ d.val=1)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (ElevenGate w a b c d) := by
  unfold ElevenGate
  infer_instance
private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (SeventeenGate w a b c d) := by
  unfold SeventeenGate
  infer_instance

private theorem eleven_checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    ElevenGate w a b c d := by
  decide +kernel
private theorem seventeen_checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    SeventeenGate w a b c d := by
  decide +kernel

theorem eleven_image (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=1)
    (last : ((row67 11 w a b).getD 3 0+c.val)/10=1)
    (future : (row69 11 w a b c d).getD 2 0∈[1,3,5,7]) :
    ElevenSource w.val a.val c.val ((row69 11 w a b c d).getD 2 0) :=
  eleven_checked w a b c d first last future

theorem seventeen_image (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (last : ((row67 17 w a b).getD 3 0+c.val)/10=1)
    (future : (row69 17 w a b c d).getD 2 0∈[11,13,15,17]) :
    SeventeenSource w.val a.val c.val d.val ((row69 17 w a b c d).getD 2 0) ∧
    (((row69 17 w a b c d).getD 2 0=15) →
      row68 17 w a b c=[3,18,5,9] ∧ d.val=1) :=
  seventeen_checked w a b c d first last future

theorem eleven_values (w a c z : Nat) (h : ElevenSource w a c z) :
    w∈[12,13,16,17,18] := by
  simp [ElevenSource] at h
  rcases h.2 with h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  all_goals simp

theorem seventeen_values (w a c d z : Nat) (h : SeventeenSource w a c d z) :
    w∈[2,3,7,8] := by
  rcases h with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h.2 with h | h | h | h
    all_goals rcases h with ⟨rfl,rfl,rfl⟩
    all_goals simp
  · rcases h.2.2.2 with h | h
    · simp [h.1]
    · simp [h.1]

#print axioms eleven_image
#print axioms seventeen_image
#print axioms eleven_values
#print axioms seventeen_values
end W20ScalarT240.Terminal65SeventeenFourth
