import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69FourteenThirteenNineFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (v : Fin 10) (a : Fin 2) : List Nat :=
  (step 69 [12,14,13,9,v.val] a.val).take 5
def row71 (v : Fin 10) (a b : Fin 2) : List Nat :=
  (step 70 (row70 v a) b.val).take 5
def row72 (v : Fin 10) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 v a b) c.val).take 5
def row73 (v : Fin 10) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 v a b c) d.val).take 4

def Cases (v a c d : Nat) : Prop :=
  (v=0 ∧ a=1 ∧ c=1) ∨
  (v=1 ∧ a=0 ∧ c=0) ∨
  (v=2 ∧ a=0 ∧ c=0 ∧ d=1) ∨
  (v=3 ∧ a=0 ∧ c=0) ∨
  (v=3 ∧ a=0 ∧ c=1)

def Gate (v : Fin 10) (a b c d : Fin 2) : Prop :=
  (v.val+a.val)/10=0 ∧
  (row73 v a b c d).getD 2 0≠14 ∧
  ((row73 v a b c d).getD 2 0=13 →
    ¬ (4≤(row73 v a b c d).getD 3 0 ∧
      (row73 v a b c d).getD 3 0≤14)) ∧
  ((row73 v a b c d).getD 2 0=12 →
    (row73 v a b c d).getD 3 0∈[4,8,9])

def Port (v : Fin 10) (a b c d : Fin 2) : Prop :=
  Cases v.val a.val c.val d.val ∧
  (row73 v a b c d).take 3=[11,12,12] ∧
  (row73 v a b c d).getD 3 0∈[4,8,9]

private noncomputable instance (v : Fin 10) (a b c d : Fin 2) :
    Decidable (Gate v a b c d → Port v a b c d) := by
  unfold Gate Port Cases
  infer_instance

-- New fifth69 scope only:10 × 16 cells. Old fourth69 certificates are reused.
private theorem fifth_cells : ∀ v : Fin 10, ∀ a b c d : Fin 2,
    Gate v a b c d → Port v a b c d := by
  decide +kernel

theorem certificate (v : Fin 10) (a b c d : Fin 2)
    (gate : Gate v a b c d) : Port v a b c d :=
  fifth_cells v a b c d gate

theorem fifth_values (v a c d : Nat) (h : Cases v a c d) :
    v∈[0,1,2,3] := by
  simp only [Cases,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

#print axioms certificate
#print axioms fifth_values
end W20ScalarT240.Terminal69FourteenThirteenNineFifth
