import P196.W20ScalarT240.Terminal49FourthFutureAlgebra
import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal49LowTenEleven
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def Allowed (x y a : Nat) : Prop :=
  (x=7 ∧ (y,a)∈[(0,1),(1,0),(1,1),(2,0),(4,1),(5,0),(5,1),(6,0),(6,1)]) ∨
  (x=9 ∧ (y,a)∈[(1,0),(1,1),(2,0),(3,1),(4,0),(5,1),(6,0),(6,1),(8,0),(8,1),(9,0)])

private instance (x y a : Nat) : Decidable (Allowed x y a) := by
  unfold Allowed
  infer_instance

/-- Projection of the accepted four-column cover; no classifier is repeated. -/
theorem source_ten (x y a : Nat) (hx : x∈[6,7,8,9])
    (h : Terminal49FourthFuture.FourthCover 0 1 x y a 10) :
    Allowed x y a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h6 | h7 | h8 | h9
  · simp [Terminal49FourthFuture.FourthCover,h6] at h
  · apply Or.inl
    refine ⟨h7,?_⟩
    simpa [Terminal49FourthFuture.FourthCover,h7] using h
  · simp [Terminal49FourthFuture.FourthCover,h8] at h
  · apply Or.inr
    refine ⟨h9,?_⟩
    simpa [Terminal49FourthFuture.FourthCover,h9] using h

def row50 (x y z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,8,x.val,y.val,z.val] a.val).take 5
def row51 (x y z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 x y z a) b.val).take 5
def row52 (x y z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 x y z a b) c.val).take 5
def row53 (x y z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 x y z a b c) d.val).take 4

def Port (x y z a b c : Nat) : Prop :=
  (x,y,z,a,c)∈[(7,0,11,0,1),(7,0,13,1,0),(7,0,15,1,1),(7,0,18,0,0),
    (7,5,1,0,1),(7,5,3,1,0),(7,5,5,1,1),(7,5,8,0,0),
    (9,3,10,0,1),(9,8,0,0,1)] ∨
  (x=9 ∧ y=8 ∧ z=4 ∧ a=1 ∧ b=1 ∧ c=1)

def Profile (x y z : Fin 19) (a b c d : Fin 2) : Prop :=
  Port x.val y.val z.val a.val b.val c.val ∧
  row51 x y z a b∈[[6,8,13,6,3],[6,8,13,6,8],[6,8,17,16,7]] ∧
  row52 x y z a b c∈[[13,17,6,13,7],[13,17,6,13,16],[13,17,15,13,16]] ∧
  row53 x y z a b c d=[12,14,10,11]

private def Gate (x y z : Fin 19) (a b c d : Fin 2) : Prop :=
  Allowed x.val y.val ((z.val+a.val)/10) →
  (norm ((row51 x y z a b).drop 2).reverse c.val).2=1 →
  (row50 x y z a).take 2=[0,17] →
  (row51 x y z a b).take 2=[6,8] →
  (row52 x y z a b c).take 2=[13,17] →
  row53 x y z a b c d=[12,14,10,11] →
  Profile x y z a b c d

set_option synthInstance.maxSize 4096 in
private instance (x y z : Fin 19) (a b c d : Fin 2) : Decidable (Gate x y z a b c d) := by
  unfold Gate Profile Port
  infer_instance

private theorem cell7 : ∀ y z : Fin 19, ∀ a b c d : Fin 2, Gate 7 y z a b c d := by
  decide +kernel
private theorem cell9 : ∀ y z : Fin 19, ∀ a b c d : Fin 2, Gate 9 y z a b c d := by
  decide +kernel

theorem certificate (x y z : Fin 19) (a b c d : Fin 2)
    (hs : Allowed x.val y.val ((z.val+a.val)/10))
    (h51carry : (norm ((row51 x y z a b).drop 2).reverse c.val).2=1)
    (h50 : (row50 x y z a).take 2=[0,17])
    (h51 : (row51 x y z a b).take 2=[6,8])
    (h52 : (row52 x y z a b c).take 2=[13,17])
    (h53 : row53 x y z a b c d=[12,14,10,11]) :
    Profile x y z a b c d := by
  have hx : x.val=7 ∨ x.val=9 := hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rcases hx with hx | hx
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell7 y z a b c d hs h51carry h50 h51 h52 h53
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell9 y z a b c d hs h51carry h50 h51 h52 h53

#print axioms source_ten
#print axioms certificate
end W20ScalarT240.Terminal49LowTenEleven
