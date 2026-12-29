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

private theorem cell_7_0 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 0 z a b c d := by
  decide +kernel

private theorem cell_7_1 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 1 z a b c d := by
  decide +kernel

private theorem cell_7_2 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 2 z a b c d := by
  decide +kernel

private theorem cell_7_3 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 3 z a b c d := by
  decide +kernel

private theorem cell_7_4 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 4 z a b c d := by
  decide +kernel

private theorem cell_7_5 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 5 z a b c d := by
  decide +kernel

private theorem cell_7_6 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 6 z a b c d := by
  decide +kernel

private theorem cell_7_7 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 7 z a b c d := by
  decide +kernel

private theorem cell_7_8 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 8 z a b c d := by
  decide +kernel

private theorem cell_7_9 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 9 z a b c d := by
  decide +kernel

private theorem cell_7_10 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 10 z a b c d := by
  decide +kernel

private theorem cell_7_11 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 11 z a b c d := by
  decide +kernel

private theorem cell_7_12 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 12 z a b c d := by
  decide +kernel

private theorem cell_7_13 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 13 z a b c d := by
  decide +kernel

private theorem cell_7_14 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 14 z a b c d := by
  decide +kernel

private theorem cell_7_15 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 15 z a b c d := by
  decide +kernel

private theorem cell_7_16 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 16 z a b c d := by
  decide +kernel

private theorem cell_7_17 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 17 z a b c d := by
  decide +kernel

private theorem cell_7_18 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 7 18 z a b c d := by
  decide +kernel

private theorem cell7 : ∀ y z : Fin 19, ∀ a b c d : Fin 2, Gate 7 y z a b c d := by
  intro y z a b c d
  have hy : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases hy with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ey : y=(0 : Fin 19) := Fin.ext h0
    simpa only [ey] using cell_7_0 z a b c d
  · have ey : y=(1 : Fin 19) := Fin.ext h1
    simpa only [ey] using cell_7_1 z a b c d
  · have ey : y=(2 : Fin 19) := Fin.ext h2
    simpa only [ey] using cell_7_2 z a b c d
  · have ey : y=(3 : Fin 19) := Fin.ext h3
    simpa only [ey] using cell_7_3 z a b c d
  · have ey : y=(4 : Fin 19) := Fin.ext h4
    simpa only [ey] using cell_7_4 z a b c d
  · have ey : y=(5 : Fin 19) := Fin.ext h5
    simpa only [ey] using cell_7_5 z a b c d
  · have ey : y=(6 : Fin 19) := Fin.ext h6
    simpa only [ey] using cell_7_6 z a b c d
  · have ey : y=(7 : Fin 19) := Fin.ext h7
    simpa only [ey] using cell_7_7 z a b c d
  · have ey : y=(8 : Fin 19) := Fin.ext h8
    simpa only [ey] using cell_7_8 z a b c d
  · have ey : y=(9 : Fin 19) := Fin.ext h9
    simpa only [ey] using cell_7_9 z a b c d
  · have ey : y=(10 : Fin 19) := Fin.ext h10
    simpa only [ey] using cell_7_10 z a b c d
  · have ey : y=(11 : Fin 19) := Fin.ext h11
    simpa only [ey] using cell_7_11 z a b c d
  · have ey : y=(12 : Fin 19) := Fin.ext h12
    simpa only [ey] using cell_7_12 z a b c d
  · have ey : y=(13 : Fin 19) := Fin.ext h13
    simpa only [ey] using cell_7_13 z a b c d
  · have ey : y=(14 : Fin 19) := Fin.ext h14
    simpa only [ey] using cell_7_14 z a b c d
  · have ey : y=(15 : Fin 19) := Fin.ext h15
    simpa only [ey] using cell_7_15 z a b c d
  · have ey : y=(16 : Fin 19) := Fin.ext h16
    simpa only [ey] using cell_7_16 z a b c d
  · have ey : y=(17 : Fin 19) := Fin.ext h17
    simpa only [ey] using cell_7_17 z a b c d
  · have ey : y=(18 : Fin 19) := Fin.ext h18
    simpa only [ey] using cell_7_18 z a b c d
private theorem cell_9_0 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 0 z a b c d := by
  decide +kernel

private theorem cell_9_1 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 1 z a b c d := by
  decide +kernel

private theorem cell_9_2 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 2 z a b c d := by
  decide +kernel

private theorem cell_9_3 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 3 z a b c d := by
  decide +kernel

private theorem cell_9_4 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 4 z a b c d := by
  decide +kernel

private theorem cell_9_5 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 5 z a b c d := by
  decide +kernel

private theorem cell_9_6 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 6 z a b c d := by
  decide +kernel

private theorem cell_9_7 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 7 z a b c d := by
  decide +kernel

private theorem cell_9_8 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 8 z a b c d := by
  decide +kernel

private theorem cell_9_9 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 9 z a b c d := by
  decide +kernel

private theorem cell_9_10 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 10 z a b c d := by
  decide +kernel

private theorem cell_9_11 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 11 z a b c d := by
  decide +kernel

private theorem cell_9_12 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 12 z a b c d := by
  decide +kernel

private theorem cell_9_13 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 13 z a b c d := by
  decide +kernel

private theorem cell_9_14 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 14 z a b c d := by
  decide +kernel

private theorem cell_9_15 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 15 z a b c d := by
  decide +kernel

private theorem cell_9_16 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 16 z a b c d := by
  decide +kernel

private theorem cell_9_17 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 17 z a b c d := by
  decide +kernel

private theorem cell_9_18 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 9 18 z a b c d := by
  decide +kernel

private theorem cell9 : ∀ y z : Fin 19, ∀ a b c d : Fin 2, Gate 9 y z a b c d := by
  intro y z a b c d
  have hy : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases hy with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ey : y=(0 : Fin 19) := Fin.ext h0
    simpa only [ey] using cell_9_0 z a b c d
  · have ey : y=(1 : Fin 19) := Fin.ext h1
    simpa only [ey] using cell_9_1 z a b c d
  · have ey : y=(2 : Fin 19) := Fin.ext h2
    simpa only [ey] using cell_9_2 z a b c d
  · have ey : y=(3 : Fin 19) := Fin.ext h3
    simpa only [ey] using cell_9_3 z a b c d
  · have ey : y=(4 : Fin 19) := Fin.ext h4
    simpa only [ey] using cell_9_4 z a b c d
  · have ey : y=(5 : Fin 19) := Fin.ext h5
    simpa only [ey] using cell_9_5 z a b c d
  · have ey : y=(6 : Fin 19) := Fin.ext h6
    simpa only [ey] using cell_9_6 z a b c d
  · have ey : y=(7 : Fin 19) := Fin.ext h7
    simpa only [ey] using cell_9_7 z a b c d
  · have ey : y=(8 : Fin 19) := Fin.ext h8
    simpa only [ey] using cell_9_8 z a b c d
  · have ey : y=(9 : Fin 19) := Fin.ext h9
    simpa only [ey] using cell_9_9 z a b c d
  · have ey : y=(10 : Fin 19) := Fin.ext h10
    simpa only [ey] using cell_9_10 z a b c d
  · have ey : y=(11 : Fin 19) := Fin.ext h11
    simpa only [ey] using cell_9_11 z a b c d
  · have ey : y=(12 : Fin 19) := Fin.ext h12
    simpa only [ey] using cell_9_12 z a b c d
  · have ey : y=(13 : Fin 19) := Fin.ext h13
    simpa only [ey] using cell_9_13 z a b c d
  · have ey : y=(14 : Fin 19) := Fin.ext h14
    simpa only [ey] using cell_9_14 z a b c d
  · have ey : y=(15 : Fin 19) := Fin.ext h15
    simpa only [ey] using cell_9_15 z a b c d
  · have ey : y=(16 : Fin 19) := Fin.ext h16
    simpa only [ey] using cell_9_16 z a b c d
  · have ey : y=(17 : Fin 19) := Fin.ext h17
    simpa only [ey] using cell_9_17 z a b c d
  · have ey : y=(18 : Fin 19) := Fin.ext h18
    simpa only [ey] using cell_9_18 z a b c d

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
