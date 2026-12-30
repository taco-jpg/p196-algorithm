import P196.W20ScalarT240.Terminal61ThirdAlgebra
import P196.W20ScalarT240.Terminal57SevenThirdAlgebra
import P196.W20ScalarT240.Terminal57NineThirdAlgebra

namespace W20ScalarT240.Terminal57Fourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source (k : Nat) (x : Fin 19) : List Nat :=
  [8,k,if k=7 then 4 else 7,x.val]
def row58 (k : Nat) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 (source k x) a.val).take 4
def row59 (k : Nat) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 k x a) b.val).take 4
def row60 (k : Nat) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 k x a b) c.val).take 4
def row61 (k : Nat) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 k x a b c) d.val).take 3

def PriorSeven (x : Fin 19) (a b c d : Fin 2) : Prop :=
  Terminal57SevenThird.Selection 4 ((x.val+a.val)/10)
    (((row58 7 x a).getD 3 0+b.val)/10) ((row61 7 x a b c d).getD 1 0) ∧
    ((row59 7 x a b).getD 3 0+c.val)/10=1
def PriorNine (x : Fin 19) (a b c d : Fin 2) : Prop :=
  Terminal57NineThird.Selection ((x.val+a.val)/10)
    (((row59 9 x a b).getD 3 0+c.val)/10)
    (((row60 9 x a b c).getD 3 0+d.val)/10)
    ((row61 9 x a b c d).getD 1 0)

def Selection (k x a y z : Nat) : Prop :=
  (k,x,a,y,z)∈[(7,10,1,6,3),
    (7,10,1,6,4),
    (7,11,1,6,8),
    (7,12,0,6,9),
    (7,12,1,6,3),
    (7,13,0,6,4),
    (7,14,0,6,8),
    (7,14,0,6,9),
    (9,2,1,6,3),
    (9,3,0,6,4),
    (9,4,0,6,8),
    (9,4,0,6,9),
    (9,7,0,6,3),
    (9,7,1,6,4),
    (9,8,1,6,8),
    (9,8,1,6,9),
    (9,13,1,8,11),
    (9,18,0,8,11)]

def Gate (k : Nat) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row58 k x a).getD 0 0=16 →
  (row59 k x a b).getD 0 0=15 →
  (row60 k x a b c).getD 0 0=11 →
  (row61 k x a b c d).getD 0 0=7 →
  (k=7 → PriorSeven x a b c d) →
  (k=9 → PriorNine x a b c d) →
  Terminal61Third.ThirdValues ((row61 k x a b c d).getD 1 0)
    ((row61 k x a b c d).getD 2 0) →
  Selection k x.val a.val ((row61 k x a b c d).getD 1 0)
    ((row61 k x a b c d).getD 2 0)
set_option synthInstance.maxSize 4096 in
private noncomputable instance (k : Nat) (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate k x a b c d) := by
  unfold Gate PriorSeven PriorNine Terminal57SevenThird.Selection
    Terminal57NineThird.Selection Terminal61Third.ThirdValues Selection
  infer_instance

private theorem seven_case : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 7 x a b c d := by decide +kernel
private theorem nine_case : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 9 x a b c d := by decide +kernel

theorem certificate (k : Nat) (x : Fin 19) (a b c d : Fin 2)
    (hk : k=7 ∨ k=9) : Gate k x a b c d := by
  rcases hk with rfl | rfl
  · exact seven_case x a b c d
  · exact nine_case x a b c d

theorem selected_seven (k x a y z : Nat) (h : Selection k x a y z) (hk : k=7) :
    10≤x ∧ (x=10 → a=1) ∧ y=6 ∧ z∈[3,4,8,9] := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

theorem selected_nine (k x a y z : Nat) (h : Selection k x a y z) (hk : k=9) :
    x∈[2,3,4,7,8,13,18] ∧ y∈[6,8] ∧ (y=8 → z=11) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

#print axioms certificate
#print axioms selected_seven
#print axioms selected_nine
end W20ScalarT240.Terminal57Fourth
