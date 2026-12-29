import P196.W20ScalarT240.Terminal56SixIncomingAlgebra

namespace W20ScalarT240.Terminal56SixFifthThree
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def FourthGate (i : Fin 2) (z v : Fin 19) (b : Fin 2) : Prop :=
  (step 54 [5,1+9*i.val,z.val,v.val] b.val).take 4=[7,6,3,5] →
  v.val=3 ∨ v.val=12

private noncomputable instance (i : Fin 2) (z v : Fin 19) (b : Fin 2) :
    Decidable (FourthGate i z v b) := by
  unfold FourthGate
  infer_instance

private theorem fourth_cell_0 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 0 b := by
  decide +kernel

private theorem fourth_cell_1 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 1 b := by
  decide +kernel

private theorem fourth_cell_2 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 2 b := by
  decide +kernel

private theorem fourth_cell_4 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 4 b := by
  decide +kernel

private theorem fourth_cell_5 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 5 b := by
  decide +kernel

private theorem fourth_cell_6 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 6 b := by
  decide +kernel

private theorem fourth_cell_7 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 7 b := by
  decide +kernel

private theorem fourth_cell_8 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 8 b := by
  decide +kernel

private theorem fourth_cell_9 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 9 b := by
  decide +kernel

private theorem fourth_cell_10 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 10 b := by
  decide +kernel

private theorem fourth_cell_11 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 11 b := by
  decide +kernel

private theorem fourth_cell_13 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 13 b := by
  decide +kernel

private theorem fourth_cell_14 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 14 b := by
  decide +kernel

private theorem fourth_cell_15 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 15 b := by
  decide +kernel

private theorem fourth_cell_16 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 16 b := by
  decide +kernel

private theorem fourth_cell_17 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 17 b := by
  decide +kernel

private theorem fourth_cell_18 : ∀ i : Fin 2, ∀ z : Fin 19, ∀ b : Fin 2,
    FourthGate i z 18 b := by
  decide +kernel

private theorem nineteen_cases (n : Nat) (hn : n<19) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 := by
  omega

private theorem fourth_checked : ∀ i : Fin 2, ∀ z v : Fin 19, ∀ b : Fin 2,
    (step 54 [5,1+9*i.val,z.val,v.val] b.val).take 4=[7,6,3,5] →
    v.val=3 ∨ v.val=12 := by
  intro i z v b
  have choices := nineteen_cases v.val v.isLt
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : v=(0 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_0 i z b
  · have eq : v=(1 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_1 i z b
  · have eq : v=(2 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_2 i z b
  · have eq : v=(3 : Fin 19) := Fin.ext h
    subst v
    intro _
    exact Or.inl rfl
  · have eq : v=(4 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_4 i z b
  · have eq : v=(5 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_5 i z b
  · have eq : v=(6 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_6 i z b
  · have eq : v=(7 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_7 i z b
  · have eq : v=(8 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_8 i z b
  · have eq : v=(9 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_9 i z b
  · have eq : v=(10 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_10 i z b
  · have eq : v=(11 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_11 i z b
  · have eq : v=(12 : Fin 19) := Fin.ext h
    subst v
    intro _
    exact Or.inr rfl
  · have eq : v=(13 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_13 i z b
  · have eq : v=(14 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_14 i z b
  · have eq : v=(15 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_15 i z b
  · have eq : v=(16 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_16 i z b
  · have eq : v=(17 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_17 i z b
  · have eq : v=(18 : Fin 19) := Fin.ext h
    subst v
    exact fourth_cell_18 i z b

theorem source_fourth (y : Nat) (z v : Fin 19) (b : Fin 2)
    (hy : y=1 ∨ y=10)
    (hout : (step 54 [5,y,z.val,v.val] b.val).take 4=[7,6,3,5]) :
    v.val=3 ∨ v.val=12 := by
  rcases hy with rfl | rfl
  · exact fourth_checked 0 z v b hout
  · exact fourth_checked 1 z v b hout

theorem reflected_lower (v c : Nat) (hv : v=3 ∨ v=12) (hc : c≤1) :
    2≤(v+c)%10 := by
  rcases hv with rfl | rfl <;> omega

theorem fifth_one : ∀ u : Fin 19, ∀ c : Fin 2,
    (u.val+c.val)/10=0 →
    ((step 55 [7,6,3,5,u.val] c.val).take 5).getD 4 0=3 →
    u.val=1 := by
  decide +kernel

theorem selected_fifths (x : Nat) (hx : x∈[3,6,7,12,15,16]) (hthree : x≠3) :
    x∈[6,7,12,15,16] := by
  simpa only [List.mem_cons,hthree,false_or] using hx

#print axioms source_fourth
#print axioms reflected_lower
#print axioms fifth_one
#print axioms selected_fifths
end W20ScalarT240.Terminal56SixFifthThree
