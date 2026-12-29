import P196.W20ScalarT240.Terminal49FourExcluded
import P196.W20ScalarT240.OuterJoint53To61Finite

namespace W20ScalarT240.Terminal49FourthFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (u v : Fin 2) (x y : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,6+2*v.val-5*u.val,x.val,y.val] a.val).take 4
def row51 (u v : Fin 2) (x y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 u v x y a) b.val).take 4
def row52 (u v : Fin 2) (x y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 u v x y a b) c.val).take 4
def row53 (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 u v x y a b c) d.val).take 3

def FourthCover (u v x y a z : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ x=0 ∧ (y,a)∈[(9,1),(14,0),(14,1),(18,1)] ∧ z∈[1,2,4,5]) ∨
  (u=0 ∧ v=0 ∧ x=1 ∧ (y,a)∈[(9,1),(14,1)] ∧ z∈[10,11,12]) ∨
  (u=0 ∧ v=0 ∧ x=5 ∧ (y,a)∈[(4,0),(8,1),(9,0)] ∧ z∈[1,2]) ∨
  (u=0 ∧ v=0 ∧ x=6 ∧ (y,a)∈[(9,0)] ∧ z∈[10,11]) ∨
  (u=0 ∧ v=1 ∧ x=1 ∧ (y,a)∈[(11,0),(11,1),(15,1),(16,0)] ∧ z∈[4,5,6,7]) ∨
  (u=0 ∧ v=1 ∧ x=2 ∧ (y,a)∈[(10,1),(11,0),(11,1),(12,0),(15,0),(15,1),(16,0),(16,1)] ∧ z∈[10,11,12,14,15,16]) ∨
  (u=0 ∧ v=1 ∧ x=3 ∧ (y,a)∈[(9,1),(11,0),(11,1),(12,0),(12,1),(13,1),(14,0),(14,1),(15,1),(16,0),(16,1),(17,0),(18,0),(18,1)] ∧ z∈[1,2,4,5,6,7]) ∨
  (u=0 ∧ v=1 ∧ x=6 ∧ (y,a)∈[(1,0),(1,1),(4,1),(5,1),(6,0)] ∧ z∈[4,5,6,7]) ∨
  (u=0 ∧ v=1 ∧ x=7 ∧ (y,a)∈[(0,1),(1,0),(1,1),(2,0),(4,1),(5,0),(5,1),(6,0),(6,1)] ∧ z∈[10,11,12,14,15,16]) ∨
  (u=0 ∧ v=1 ∧ x=8 ∧ (y,a)∈[(1,0),(1,1),(2,0),(2,1),(3,1),(4,0),(5,1),(6,0),(6,1),(7,0),(8,0),(8,1),(9,0)] ∧ z∈[1,2,4,5,6,7]) ∨
  (u=0 ∧ v=1 ∧ x=9 ∧ (y,a)∈[(1,0),(1,1),(2,0),(3,1),(4,0),(5,1),(6,0),(6,1),(8,0),(8,1),(9,0)] ∧ z∈[10,11,12,14,15]) ∨
  (u=1 ∧ v=1 ∧ x=9 ∧ (y,a)∈[(9,1),(11,0),(11,1),(12,0),(13,1),(14,0),(14,1)] ∧ z∈[10,11,12,14,15]) ∨
  (u=1 ∧ v=1 ∧ x=11 ∧ (y,a)∈[(10,1),(11,0),(15,0),(15,1)] ∧ z∈[4,5,6,7]) ∨
  (u=1 ∧ v=1 ∧ x=12 ∧ (y,a)∈[(10,0),(10,1),(11,0),(11,1),(14,1),(15,0),(15,1),(16,0)] ∧ z∈[10,11,12,14,15,16]) ∨
  (u=1 ∧ v=1 ∧ x=13 ∧ (y,a)∈[(10,1),(11,0),(11,1),(12,0),(13,0),(13,1),(14,0),(15,0),(15,1),(16,0),(16,1),(17,1),(18,0),(18,1)] ∧ z∈[1,2,4,5,6,7]) ∨
  (u=1 ∧ v=1 ∧ x=14 ∧ (y,a)∈[(10,1),(11,0),(11,1),(13,0),(13,1),(14,0)] ∧ z∈[10,11,12,14,15]) ∨
  (u=1 ∧ v=1 ∧ x=16 ∧ (y,a)∈[(0,1),(1,0),(4,0),(5,0),(5,1),(9,0)] ∧ z∈[4,5,6,7]) ∨
  (u=1 ∧ v=1 ∧ x=17 ∧ (y,a)∈[(0,0),(0,1),(1,0),(1,1),(4,0),(4,1),(5,0),(5,1),(6,0),(9,0)] ∧ z∈[10,11,12,14,15,16]) ∨
  (u=1 ∧ v=1 ∧ x=18 ∧ (y,a)∈[(0,1),(1,0),(1,1),(2,0),(3,0),(3,1),(5,0),(5,1),(6,0),(6,1),(7,1),(8,0),(8,1)] ∧ z∈[1,2,4,5,6,7])

set_option synthInstance.maxSize 16384 in
private noncomputable instance (u v x y a z : Nat) : Decidable (FourthCover u v x y a z) := by
  unfold FourthCover
  infer_instance

def Gate (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+(y.val+a.val)/10)/10=u.val →
  ((row51 u v x y a b).getD 2 0+((row51 u v x y a b).getD 3 0+c.val)/10)/10=v.val →
  (row50 u v x y a).take 2=[0,13+4*v.val-9*u.val] →
  (row51 u v x y a b).take 2=[6,4+4*v.val] →
  (row52 u v x y a b c).take 2=[13,8+9*v.val] →
  OuterJoint53To61.JointPair ((row53 u v x y a b c d).getD 1 0)
    ((row53 u v x y a b c d).getD 2 0) →
  FourthCover u.val v.val x.val y.val a.val ((row53 u v x y a b c d).getD 2 0)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate u v x y a b c d) := by
  unfold Gate OuterJoint53To61.JointPair OuterJoint53To61.third10 OuterJoint53To61.third14
  infer_instance

private theorem cell_00_0 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 0 0 y a b c d := by
  decide +kernel

private theorem cell_00_1 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 0 1 y a b c d := by
  decide +kernel

private theorem cell_00_5 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 0 5 y a b c d := by
  decide +kernel

private theorem cell_00_6 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 0 6 y a b c d := by
  decide +kernel

private theorem cell_01_1 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 1 y a b c d := by
  decide +kernel

private theorem cell_01_2 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 2 y a b c d := by
  decide +kernel

private theorem cell_01_3 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 3 y a b c d := by
  decide +kernel

private theorem cell_01_6 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 6 y a b c d := by
  decide +kernel

private theorem cell_01_7 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 7 y a b c d := by
  decide +kernel

private theorem cell_01_8 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 8 y a b c d := by
  decide +kernel

private theorem cell_01_9 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 1 9 y a b c d := by
  decide +kernel

private theorem cell_11_9 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 9 y a b c d := by
  decide +kernel

private theorem cell_11_11 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 11 y a b c d := by
  decide +kernel

private theorem cell_11_12 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 12 y a b c d := by
  decide +kernel

private theorem cell_11_13 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 13 y a b c d := by
  decide +kernel

private theorem cell_11_14 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 14 y a b c d := by
  decide +kernel

private theorem cell_11_16 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 16 y a b c d := by
  decide +kernel

private theorem cell_11_17 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 17 y a b c d := by
  decide +kernel

private theorem cell_11_18 : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 1 18 y a b c d := by
  decide +kernel

theorem certificate (u v : Fin 2) (x y : Fin 19) (a b c d : Fin 2)
    (prior : Terminal49Four.RegularThirdCover u.val v.val x.val) : Gate u v x y a b c d := by
  rcases prior with ⟨hu,hv,hx⟩ | ⟨hu,hv,hx⟩ | ⟨hu,hv,hx⟩
  · have eu : u=(0 : Fin 2) := Fin.ext hu
    have ev : v=(0 : Fin 2) := Fin.ext hv
    subst u; subst v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h0 | h1 | h5 | h6
    · have ex : x=(0 : Fin 19) := Fin.ext h0
      simpa only [ex] using cell_00_0 y a b c d
    · have ex : x=(1 : Fin 19) := Fin.ext h1
      simpa only [ex] using cell_00_1 y a b c d
    · have ex : x=(5 : Fin 19) := Fin.ext h5
      simpa only [ex] using cell_00_5 y a b c d
    · have ex : x=(6 : Fin 19) := Fin.ext h6
      simpa only [ex] using cell_00_6 y a b c d
  · have eu : u=(0 : Fin 2) := Fin.ext hu
    have ev : v=(1 : Fin 2) := Fin.ext hv
    subst u; subst v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h1 | h2 | h3 | h6 | h7 | h8 | h9
    · have ex : x=(1 : Fin 19) := Fin.ext h1
      simpa only [ex] using cell_01_1 y a b c d
    · have ex : x=(2 : Fin 19) := Fin.ext h2
      simpa only [ex] using cell_01_2 y a b c d
    · have ex : x=(3 : Fin 19) := Fin.ext h3
      simpa only [ex] using cell_01_3 y a b c d
    · have ex : x=(6 : Fin 19) := Fin.ext h6
      simpa only [ex] using cell_01_6 y a b c d
    · have ex : x=(7 : Fin 19) := Fin.ext h7
      simpa only [ex] using cell_01_7 y a b c d
    · have ex : x=(8 : Fin 19) := Fin.ext h8
      simpa only [ex] using cell_01_8 y a b c d
    · have ex : x=(9 : Fin 19) := Fin.ext h9
      simpa only [ex] using cell_01_9 y a b c d
  · have eu : u=(1 : Fin 2) := Fin.ext hu
    have ev : v=(1 : Fin 2) := Fin.ext hv
    subst u; subst v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h9 | h11 | h12 | h13 | h14 | h16 | h17 | h18
    · have ex : x=(9 : Fin 19) := Fin.ext h9
      simpa only [ex] using cell_11_9 y a b c d
    · have ex : x=(11 : Fin 19) := Fin.ext h11
      simpa only [ex] using cell_11_11 y a b c d
    · have ex : x=(12 : Fin 19) := Fin.ext h12
      simpa only [ex] using cell_11_12 y a b c d
    · have ex : x=(13 : Fin 19) := Fin.ext h13
      simpa only [ex] using cell_11_13 y a b c d
    · have ex : x=(14 : Fin 19) := Fin.ext h14
      simpa only [ex] using cell_11_14 y a b c d
    · have ex : x=(16 : Fin 19) := Fin.ext h16
      simpa only [ex] using cell_11_16 y a b c d
    · have ex : x=(17 : Fin 19) := Fin.ext h17
      simpa only [ex] using cell_11_17 y a b c d
    · have ex : x=(18 : Fin 19) := Fin.ext h18
      simpa only [ex] using cell_11_18 y a b c d

#print axioms certificate
end W20ScalarT240.Terminal49FourthFuture
