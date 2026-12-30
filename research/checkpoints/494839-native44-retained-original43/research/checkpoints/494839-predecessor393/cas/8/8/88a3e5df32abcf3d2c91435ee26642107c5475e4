import P196.W20ScalarT240.Terminal49ThreeNineAlgebra
import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal49HighTenEleven
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def row50 (y z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,3,9,y.val,z.val] a.val).take 5
def row51 (y z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 y z a) b.val).take 5
def row52 (y z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 y z a b) c.val).take 5
def row53 (y z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 y z a b c) d.val).take 4

/-- This is a projection of the already accepted high49 selection. -/
theorem source_ten (y a b c e : Nat) (hc : c≤1)
    (h : Terminal49ThreeNine.Selection y a b c 10 e) :
    (y=11 ∧ a=0 ∧ c=1) ∨ (y=13 ∧ a=1 ∧ c=0) := by
  rcases h with h | h | h | h | h | h | h
  · omega
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1⟩
  · omega
  · omega
  · exact Or.inr ⟨h.1,h.2.1,by omega⟩
  · omega
  · omega

def Profile (y z : Fin 19) (a b c d : Fin 2) : Prop :=
  y.val=13 ∧ z.val=9 ∧ a.val=1 ∧ c.val=1 ∧
  row50 y z a=[0,8,9,7,0] ∧
  row51 y z a b=[6,8,17,16,7] ∧
  row52 y z a b c=[13,17,15,13,16] ∧
  row53 y z a b c d=[12,14,10,11]

private def Gate (y z : Fin 19) (a b c d : Fin 2) : Prop :=
  ((y.val=11 ∧ (z.val+a.val)/10=0 ∧ ((row51 y z a b).getD 4 0+c.val)/10=1) ∨
   (y.val=13 ∧ (z.val+a.val)/10=1 ∧ ((row51 y z a b).getD 4 0+c.val)/10=0)) →
  (row50 y z a).take 3=[0,8,9] →
  (row51 y z a b).take 3=[6,8,17] →
  (row52 y z a b c).take 3=[13,17,15] →
  row53 y z a b c d=[12,14,10,11] →
  Profile y z a b c d

set_option synthInstance.maxSize 4096 in
private instance (y z : Fin 19) (a b c d : Fin 2) : Decidable (Gate y z a b c d) := by
  unfold Gate Profile
  infer_instance

private theorem cell11 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 11 z a b c d := by
  decide +kernel
private theorem cell13 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 13 z a b c d := by
  decide +kernel

/-- Only the newly exposed fifth column is checked; the prior selection is reused. -/
theorem certificate (y z : Fin 19) (a b c d : Fin 2)
    (hg : (y.val=11 ∧ (z.val+a.val)/10=0 ∧ ((row51 y z a b).getD 4 0+c.val)/10=1) ∨
      (y.val=13 ∧ (z.val+a.val)/10=1 ∧ ((row51 y z a b).getD 4 0+c.val)/10=0))
    (h50 : (row50 y z a).take 3=[0,8,9])
    (h51 : (row51 y z a b).take 3=[6,8,17])
    (h52 : (row52 y z a b c).take 3=[13,17,15])
    (h53 : row53 y z a b c d=[12,14,10,11]) : Profile y z a b c d := by
  have hy : y.val=11 ∨ y.val=13 := hg.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rcases hy with hy | hy
  · have eqy : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact cell11 z a b c d hg h50 h51 h52 h53
  · have eqy : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact cell13 z a b c d hg h50 h51 h52 h53

#print axioms source_ten
#print axioms certificate
end W20ScalarT240.Terminal49HighTenEleven
