import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal54FifteenSourceClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def «prefix» (i : Fin 5) : List Nat :=
  [[5,1,6,9],[5,10,6,9],[5,10,6,18],[5,1,15,18],[5,1,6,18]].getD i.val []
def triple (j : Fin 3) : List Nat :=
  [[5,1,6],[5,10,6],[5,1,15]].getD j.val []
def row55 (i : Fin 5) (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 54 («prefix» i ++ [p.val]) a.val).take 5
def row56 (i : Fin 5) (p : Fin 19) (a b : Fin 2) : List Nat :=
  (step 55 (row55 i p a) b.val).take 5
def row57 (i : Fin 5) (p : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 56 (row56 i p a b) c.val).take 4

private def Gate (i : Fin 5) (p : Fin 19) (a b c : Fin 2) : Prop :=
  (row55 i p a).take 4=[7,6,7,15] →
  ((row55 i p a).getD 4 0+b.val)/10=0 →
  (row56 i p a b).take 4=[14,12,15,10] →
  (row57 i p a b c).take 3=[8,9,7] →
  (row57 i p a b c).getD 3 0∈[0,1,9,10]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 5) (p : Fin 19) (a b c : Fin 2) :
    Decidable (Gate i p a b c) := by
  unfold Gate
  infer_instance

private theorem finite_gate :
    ∀ i : Fin 5, ∀ p : Fin 19, ∀ a b c : Fin 2, Gate i p a b c := by
  decide +kernel

theorem forbidden_fourth (i : Fin 5) (p : Fin 19) (a b c : Fin 2)
    (q55 : (row55 i p a).take 4=[7,6,7,15])
    (cut55 : ((row55 i p a).getD 4 0+b.val)/10=0)
    (q56 : (row56 i p a b).take 4=[14,12,15,10])
    (q57 : (row57 i p a b c).take 3=[8,9,7]) :
    (row57 i p a b c).getD 3 0∈[0,1,9,10] :=
  finite_gate i p a b c q55 cut55 q56 q57

theorem disjoint_fourth (w : Nat)
    (bad : w∈[0,1,9,10]) (good : w∈[3,4,7,8,13,18]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bad good
  omega

private def InverseGate (j : Fin 3) (x : Fin 19) (a : Fin 2) : Prop :=
  (step 54 (triple j ++ [x.val]) a.val).take 4=[7,6,7,15] →
  ∃ i : Fin 5, triple j ++ [x.val]=«prefix» i

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 3) (x : Fin 19) (a : Fin 2) :
    Decidable (InverseGate j x a) := by
  unfold InverseGate
  letI witness_decision :
      Decidable (∃ i : Fin 5, triple j ++ [x.val]=«prefix» i) := by
    exact if h0 : triple j ++ [x.val]=«prefix» ⟨0,by decide⟩ then
      isTrue ⟨⟨0,by decide⟩,h0⟩
    else if h1 : triple j ++ [x.val]=«prefix» ⟨1,by decide⟩ then
      isTrue ⟨⟨1,by decide⟩,h1⟩
    else if h2 : triple j ++ [x.val]=«prefix» ⟨2,by decide⟩ then
      isTrue ⟨⟨2,by decide⟩,h2⟩
    else if h3 : triple j ++ [x.val]=«prefix» ⟨3,by decide⟩ then
      isTrue ⟨⟨3,by decide⟩,h3⟩
    else if h4 : triple j ++ [x.val]=«prefix» ⟨4,by decide⟩ then
      isTrue ⟨⟨4,by decide⟩,h4⟩
    else
      isFalse (by
        rintro ⟨⟨i,hi⟩,equal⟩
        have values : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
        rcases values with rfl | rfl | rfl | rfl | rfl
        · exact h0 equal
        · exact h1 equal
        · exact h2 equal
        · exact h3 equal
        · exact h4 equal)
  infer_instance

private theorem inverse_gate :
    ∀ j : Fin 3, ∀ x : Fin 19, ∀ a : Fin 2, InverseGate j x a := by
  decide +kernel

theorem source_inverse (j : Fin 3) (x : Fin 19) (a : Fin 2)
    (image : (step 54 (triple j ++ [x.val]) a.val).take 4=[7,6,7,15]) :
    ∃ i : Fin 5, triple j ++ [x.val]=«prefix» i :=
  inverse_gate j x a image

#print axioms forbidden_fourth
#print axioms disjoint_fourth
#print axioms source_inverse
end W20ScalarT240.Terminal54FifteenSourceClosed
